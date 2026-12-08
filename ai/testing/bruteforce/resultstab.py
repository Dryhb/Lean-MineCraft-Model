"""GUI tab "BF results": browse the results database of a brute-force Problem (problem/<name>/problem.toml), READ-ONLY
(the search may keep writing). Everything problem-specific comes from the config: outcome codes ([results].codes), tower decoding
(geometry, alphabet), fully built states (constant blocks + tower), trigger, tmax. Database schema = pinhole.py's (runs / chunks / special).
Double-click an entry: the state is rebuilt, simulated again with `umtest` (own process, nice 10, own temp folder) and shown in the 3D viewer.
Query/world code is Qt-free (`query`, `runs_summary`, `world_files`) so it can be tested headless."""
import json, os, re, subprocess, sys, tempfile, zlib
import numpy as np
from pathlib import Path
HERE = Path(__file__).resolve().parent
TESTING = HERE.parent
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(TESTING / "tools"))
import problems, decode, chunkz
from PySide6.QtCore import Qt, QThread, Signal, QTimer
from PySide6.QtGui import QGuiApplication
from PySide6.QtWidgets import (QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QTableWidget, QTableWidgetItem, QComboBox, QSpinBox,
    QLineEdit, QLabel, QCheckBox, QFileDialog, QAbstractItemView, QSplitter, QMessageBox, QMenu)
import matplotlib
matplotlib.use('QtAgg')
from matplotlib.backends.backend_qtagg import FigureCanvasQTAgg as Canvas
from matplotlib.figure import Figure

UMTEST = TESTING.parent / "lean/.lake/build/bin/umtest"
OUTCOMES = {  # label -> outcome names of [results].codes ("dead" = bytes 0..dead_long-1 scanned in the chunks; loops live in the chunks too)
    "dead (steady state)": "dead", "flying machine": ("flying",), "loops in place": ("loop_in_place",), "undecided (tmax)": ("undecided",),
    "out of scope": ("out_of_scope",), "any non-dead (notable)": ("flying", "loop_in_place", "undecided", "out_of_scope", "dead_long"),
    "everything simulated": "all"}
ORDERS = ["gt, longest first", "gt, shortest first", "height, tallest first", "height, shortest first", "index"]
CAP = 200000   # candidates examined per query (unless the order lets us stop early)
LABEL = {"flying": "FLYING MACHINE", "loop_in_place": "loops in place", "undecided": "undecided (tmax)", "out_of_scope": "out of scope", "dead_long": "dead after >= 240 gt"}


def connect(path): return problems.connect(path)


RUN_TABLES = ("chunks", "special", "traces", "ccheck", "cmismatch", "runs")   # every table keyed by `run` (runs last)


def remove_runs(path, runs):
    """delete all stored results of `runs` from the db at `path` -> {table: rows deleted}. Takes the same exclusive <db>.lock as the searches
    (pinhole.py / bfdriver.py), so it refuses (RuntimeError) while a search is writing the db, and no search can start meanwhile."""
    import fcntl, sqlite3
    lk = open(path + ".lock", "a+")
    try:
        try: fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            lk.seek(0); raise RuntimeError(f"a search is writing this database (pid {lk.read().strip() or '?'}): stop it first")
        con = sqlite3.connect(path, timeout=30); out = {}
        try:
            have = {t for (t,) in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            with con:
                for t in RUN_TABLES:
                    if t in have: out[t] = con.execute(f"DELETE FROM {t} WHERE run IN ({','.join('?' * len(runs))})", list(runs)).rowcount
            con.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        finally: con.close()
        return out
    finally: lk.close()


def runs_summary(con, C):
    """one dict per db run: progress, simulated, outcome counts, gt statistics. C = [results].codes"""
    out = []; spc = {}
    for r, c, n in con.execute("SELECT run, code, COUNT(*) FROM special GROUP BY run, code"): spc.setdefault(r, {})[c] = n
    DL = C["dead_long"]
    for r, params, tot, done, sim, busy, wall, hist in con.execute("SELECT run, params, raw_total, done_raw, sim, busy_ms, wall, hist FROM runs ORDER BY run"):
        h = {int(k): v for k, v in json.loads(hist).items()}
        dead = {k: v for k, v in h.items() if k < DL}; nd = sum(dead.values()); sp = spc.get(r, {})
        out.append({"run": r, "done": done, "total": tot, "sim": sim, "pruned": done - sim, "dead": nd, "max_gt": max(dead) if dead else None,
                    "mean_gt": sum(k * v for k, v in dead.items()) / nd if nd else None, "flying": sp.get(C["flying"], 0),
                    "loop": h.get(C["loop_in_place"], 0), "timeout": sp.get(C["undecided"], 0), "oos": sp.get(C["out_of_scope"], 0),
                    "long": sp.get(DL, 0), "att_s": sim / (busy / 1000) if busy else None, "wall": wall, "hist": h, "params": json.loads(params)})
    return out


def summary_of(path, C):
    """runs_summary() of the db at `path`, cached (problems.db_cached; preloaded in the background by gui.py)."""
    return problems.db_cached(path, ("runs_summary", json.dumps(C, sort_keys=True)), lambda con: runs_summary(con, C))


def query(con, prob, run, outcome, gmin, gmax, contains, order, limit):
    """-> (rows, truncated). row = dict(run, idx, tower, height, code, gt, info). run None = all runs of the problem found in the db;
    gmin/gmax None = open. gt of flying machines is -1 (never in a range unless asked: they are selected by outcome)."""
    C = prob.codes; DL, FLY, LOOP = C["dead_long"], C["flying"], C["loop_in_place"]
    kind = OUTCOMES[outcome]; kind = kind if isinstance(kind, str) else tuple(C[n] for n in kind)
    have = {r for (r,) in con.execute("SELECT run FROM runs")}
    runs = [run] if run else sorted(have & set(prob.runs))
    rows, trunc = [], False
    by_gt = order.startswith("gt"); desc = "longest" in order
    for r in runs:
        if r not in have or r not in prob.runs: continue
        def add(idx, code, gt, info):
            t = ".".join(prob.decode(r, idx))
            if contains and not all(c.strip() in t.split(".") for c in contains.split(",") if c.strip()): return
            rows.append({"run": r, "idx": idx, "tower": t, "height": t.count(".") + 1, "code": code, "gt": gt, "info": info})
        loops = kind == "all" or (isinstance(kind, tuple) and LOOP in kind)
        if kind in ("dead", "all") or loops:   # dead and loops-in-place live in the chunk bytes (loops: no gt, shown as -1)
            hist = {int(k): v for k, v in json.loads(con.execute("SELECT hist FROM runs WHERE run=?", (r,)).fetchone()[0]).items()}
            ok = lambda v: (v == LOOP and loops and gmin is None and gmax is None) or (v < DL and kind in ("dead", "all") and (gmin is None or v >= gmin) and (gmax is None or v <= gmax))
            vals = [v for v in hist if hist[v] and ok(v)]
            g = lambda v: -1 if v == LOOP else v
            if by_gt:   # take values from the wanted end until enough candidates: lets "longest" stop early
                vals.sort(key=g, reverse=desc); keep, cum = [], 0
                for v in vals:
                    keep.append(v); cum += hist[v]
                    if cum >= limit * (20 if contains else 1): break
                vals = keep
            elif sum(hist[v] for v in vals) > CAP: trunc = True
            if vals:
                wanted = np.array(sorted(v for v in vals if v != 255), np.uint8); n = 0   # pruned (255) rows are not stored in a sparse chunk
                for lo, data in con.execute("SELECT lo, data FROM chunks WHERE run=? ORDER BY lo", (r,)):
                    _, offs, vv = chunkz.sparse(data); hit = np.isin(vv, wanted)
                    for o, b in zip(offs[hit].tolist(), vv[hit].tolist()):
                        add(lo + o, b, g(b), ""); n += 1
                        if n >= CAP: trunc = True; break
                    if n >= CAP: break
        sp = None if kind == "dead" else (FLY, C["undecided"], C["out_of_scope"], DL) if kind == "all" else tuple(c for c in kind if c != LOOP)
        if sp:   # (old databases also have loop rows here; the chunk scan above covers them)
            q = "SELECT idx, code, gt, info FROM special WHERE run=? AND code IN (%s)" % ",".join(str(c) for c in sp)
            for idx, code, gt, info in con.execute(q, (r,)):
                if code != FLY and ((gmin is not None and gt < gmin) or (gmax is not None and gt > gmax)): continue
                add(idx, code, gt, info or "")
        elif kind == "dead":   # dead after >= dead_long gt
            for idx, code, gt, info in con.execute("SELECT idx, code, gt, info FROM special WHERE run=? AND code=?", (r, DL)):
                if (gmin is None or gt >= gmin) and (gmax is None or gt <= gmax): add(idx, code, gt, info or "")
    key = {"gt": lambda x: x["gt"], "height": lambda x: x["height"], "index": lambda x: (x["run"], x["idx"])}
    k = "gt" if by_gt else "height" if order.startswith("height") else "index"
    rows.sort(key=key[k], reverse=desc or order.startswith("height, tall"))
    if len(rows) > limit: rows, trunc = rows[:limit], True
    return rows, trunc


def describe(code, gt, C):
    if code <= C["dead_long"]: return f"dead after {gt} gt"
    n = problems.outcome(code, C); return LABEL.get(n, n)


def ticks_for(row, cfg, C):
    """max ticks of the replay: dead -> gt+1, loop -> 100, flying -> 2 periods after the start (>= 100), undecided -> tmax."""
    return problems.max_ticks(row["code"], row["gt"], row.get("info", ""), cfg["win"]["tmax"], C)


def world_files(d, blocks, trig):
    """start.txt / trigger.txt / end.txt for umtest: blocks [(x,y,z,name,props)] in world coords; trig = trigger.txt line (problems.trigger_line)."""
    Path(d, "start.txt").write_text("\n".join(decode.line(*b) for b in blocks) + "\n")
    Path(d, "trigger.txt").write_text(trig + "\nnoauto\n")
    Path(d, "end.txt").write_text("")


class Replay(QThread):
    done = Signal(str, str)   # trace path, error
    def __init__(s, blocks, trig, ticks):
        super().__init__(); s.blocks, s.trig, s.ticks = blocks, trig, ticks
    def run(s):
        try:
            d = tempfile.mkdtemp(prefix="bf_view_"); world_files(d, s.blocks, s.trig)
            tr = os.path.join(d, "trace.json")
            r = subprocess.run(["nice", "-n", "10", str(UMTEST), *(os.path.join(d, f) for f in ("start.txt", "trigger.txt", "end.txt")),
                                str(s.ticks), tr], cwd=str(UMTEST.parents[3]), capture_output=True, text=True, timeout=1800)
            s.done.emit(tr if os.path.exists(tr) else "", "" if os.path.exists(tr) else (r.stdout + r.stderr)[-500:])
        except Exception as e:
            s.done.emit("", str(e))


class Query(QThread):
    done = Signal(object, bool, str)
    def __init__(s, path, args):
        super().__init__(); s.path, s.args = path, args
    def run(s):
        try:
            con = connect(s.path)
            try: rows, tr = query(con, *s.args)
            finally: con.close()
            s.done.emit(rows, tr, "")
        except Exception as e:
            s.done.emit([], False, f"{type(e).__name__}: {e}")


class Num(QTableWidgetItem):
    def __init__(s, v, text=None): super().__init__(text if text is not None else str(v)); s.setData(Qt.UserRole, v)
    def __lt__(s, o):
        a, b = s.data(Qt.UserRole), o.data(Qt.UserRole)
        try: return (a if a is not None else -1e18) < (b if b is not None else -1e18)
        except TypeError: return str(a) < str(b)


def ro(tb):
    tb.setEditTriggers(QAbstractItemView.NoEditTriggers); tb.setSelectionBehavior(QAbstractItemView.SelectRows); tb.horizontalHeader().setStretchLastSection(True)
    tb.setAlternatingRowColors(True); return tb


class ResultsTab(QWidget):
    """open_view(trace_path) and add_test(name, blocks, origin, max_ticks, text, scenario_trigger) come from the main window."""
    def __init__(s, open_view, log=lambda m: None, add_test=None, make_view=None):
        super().__init__(); s.open_view, s.log, s.add_test, s.rows, s.job, s.rep, s.make_view = open_view, log, add_test, [], None, None, make_view
        s.prob = None; s.path = None; s.sm = []
        v = QVBoxLayout(s); v.setContentsMargins(2, 2, 2, 2)
        top = QHBoxLayout(); s.pc = QComboBox(); s.pc.setMinimumWidth(220); s.pc.activated.connect(lambda _: s.load(s.pc.currentData()))
        bp = QPushButton("Open problem..."); bp.clicked.connect(s.pick_problem)
        s.lp = QLabel(); s.lp.setTextInteractionFlags(Qt.TextSelectableByMouse); b = QPushButton("Other db..."); b.clicked.connect(s.pick); r = QPushButton("Refresh"); r.clicked.connect(s.refresh)
        s.auto = QCheckBox("auto (10 s)"); s.auto.toggled.connect(lambda on: s.tm.start(10000) if on else s.tm.stop())
        for w in (QLabel("Problem:"), s.pc, bp, QLabel("  db:"), s.lp, b, r, s.auto): top.addWidget(w)
        top.addStretch(); v.addLayout(top)
        s.tm = QTimer(s); s.tm.timeout.connect(s.refresh)
        s.runs = ro(QTableWidget(0, 15)); s.runs.setHorizontalHeaderLabels(["run", "done %", "simulated", "pruned", "dead", "max gt", "mean gt", "FLYING", "loops", "undecided", "oos", "dead>=240", "att/s/core", "blocks", "config vs db"])
        s.runs.setSortingEnabled(True); s.runs.sortByColumn(0, Qt.AscendingOrder); s.runs.itemSelectionChanged.connect(s.hist)
        s.runs.setSelectionMode(QAbstractItemView.ExtendedSelection); s.runs.setContextMenuPolicy(Qt.CustomContextMenu); s.runs.customContextMenuRequested.connect(s.runs_menu)
        s.runs.setToolTip("right click: remove the stored results of the selected runs")
        s.fig = Figure(figsize=(4, 3), tight_layout=True); s.cv = Canvas(s.fig); s.logy = QCheckBox("log count axis"); s.logy.toggled.connect(lambda _: s.hist())
        hx = QWidget(); hl = QVBoxLayout(hx); hl.setContentsMargins(0, 0, 0, 0); hl.addWidget(s.cv, 1); hl.addWidget(s.logy)
        q = QHBoxLayout()
        s.run = QComboBox(); s.out = QComboBox(); s.out.addItems(OUTCOMES); s.ord = QComboBox(); s.ord.addItems(ORDERS)
        s.gmin = QSpinBox(); s.gmax = QSpinBox()
        for sp in (s.gmin, s.gmax): sp.setRange(-1, 100000); sp.setSpecialValueText("any"); sp.setValue(-1)
        s.gmin.setToolTip("min gt (any = no limit)"); s.gmax.setToolTip("max gt (any = no limit)")
        s.has = QLineEdit(); s.has.returnPressed.connect(s.go)
        s.lim = QSpinBox(); s.lim.setRange(1, 200000); s.lim.setValue(1000)
        go = QPushButton("Search"); go.clicked.connect(s.go)
        for t, w in (("run", s.run), ("outcome", s.out), ("gt >=", s.gmin), ("gt <=", s.gmax), ("", s.has), ("sort", s.ord), ("max rows", s.lim)):
            if t: q.addWidget(QLabel(t))
            q.addWidget(w)
        q.addWidget(go)
        for t, (o, od) in (("Longest dead", ("dead (steady state)", "gt, longest first")), ("Flying machines", ("flying machine", "height, shortest first")),
                           ("Loops", ("loops in place", "height, shortest first"))):
            b = QPushButton(t); b.clicked.connect(lambda _=0, o=o, od=od: (s.out.setCurrentText(o), s.ord.setCurrentText(od), s.go())); q.addWidget(b)
        s.res = ro(QTableWidget(0, 7)); s.res.setHorizontalHeaderLabels(["run", "index", "tower (bottom first)", "height", "outcome", "gt", "info"])
        s.res.setSortingEnabled(True); s.res.setSelectionMode(QAbstractItemView.ExtendedSelection); s.res.setContextMenuPolicy(Qt.CustomContextMenu); s.res.customContextMenuRequested.connect(s.menu); s.res.doubleClicked.connect(s.open_row); s.res.setToolTip("double-click: replay in the 3D viewer")
        s.info = QLabel("double-click a row to replay it in the 3D viewer (max ticks = gt+1; loop 100)")
        bot = QWidget(); bl = QVBoxLayout(bot); bl.setContentsMargins(0, 0, 0, 0); bl.addLayout(q); bl.addWidget(s.res); bl.addWidget(s.info)
        top2 = QSplitter(Qt.Horizontal); top2.addWidget(s.runs); top2.addWidget(hx); top2.setSizes([800, 300])
        sp = QSplitter(Qt.Vertical); sp.addWidget(top2); sp.addWidget(bot); sp.setSizes([180, 480]); v.addWidget(sp, 1)
        for f in problems.problem_files(): s.pc.addItem(os.path.relpath(f, problems.PROBLEMS), f)
        if s.pc.count(): s.load(s.pc.itemData(0))

    def pick_problem(s):
        p = QFileDialog.getOpenFileName(s, "Problem config", problems.PROBLEMS, "Problem (*.toml)")[0]
        if p:
            if s.pc.findData(p) < 0: s.pc.addItem(p, p)
            s.pc.setCurrentIndex(s.pc.findData(p)); s.load(p)

    def load(s, path):
        try: s.prob = problems.load(path)
        except Exception as e: s.prob = None; s.info.setText(f"bad problem file: {e}"); return
        s.path = s.prob.db; s.rows = []; s.res.setRowCount(0)
        codes = sorted({a for c in s.prob.runs.values() for a in c["alphabet"]})
        s.has.setPlaceholderText(f"tower contains: {','.join(codes[:2])} (comma = all of; codes {' '.join(codes)})")
        s.refresh()

    def pick(s):
        p = QFileDialog.getOpenFileName(s, "Results database", s.path or problems.PROBLEMS, "SQLite (*.sqlite3 *.db)")[0]
        if p: s.path = p; s.refresh()

    def refresh(s):
        if not s.prob: return
        s.lp.setText(s.path or "-")
        if not s.path or not os.path.exists(s.path): s.info.setText("no database yet (start the search: BF manage tab)"); s.sm = []; s.runs.setRowCount(0); s.hist(); return
        try:
            s.sm = summary_of(s.path, s.prob.codes)
        except Exception as e:
            s.info.setText("cannot read db: %s" % e); return
        cur = s.run.currentText(); s.run.clear(); s.run.addItems(["all"] + [str(x["run"]) for x in s.sm if x["run"] in s.prob.runs]); s.run.setCurrentText(cur or "all")
        tb = s.runs; tb.setSortingEnabled(False); tb.setRowCount(len(s.sm))
        f = lambda x, d=1: None if x is None else round(x, d)
        for i, x in enumerate(s.sm):
            c = s.prob.runs.get(x["run"]); bad = s.prob.check_db(x["run"], x["params"]) if c else ["run not in the problem config"]
            vals = [x["run"], f(100 * x["done"] / x["total"]), x["sim"], x["pruned"], x["dead"], x["max_gt"], f(x["mean_gt"]), x["flying"], x["loop"], x["timeout"], x["oos"], x["long"],
                    f(x["att_s"], 0), ",".join(c["alphabet"]) if c else "?", "; ".join(bad) or "ok"]
            for j, val in enumerate(vals):
                it = Num(val, "" if val is None else (f"{val:,}" if isinstance(val, int) else str(val))); tb.setItem(i, j, it)
                if j == 7 and val: it.setBackground(Qt.green); it.setForeground(Qt.black)
                if j == 14 and bad: it.setForeground(Qt.red)
        tb.setSortingEnabled(True); h = tb.horizontalHeader(); tb.sortByColumn(h.sortIndicatorSection(), h.sortIndicatorOrder()); tb.resizeColumnsToContents()
        s.hist()

    def hist(s):
        """bars = number of dead states per death time (gt), line = cumulative %, of the selected runs (all if none)."""
        sel = [s.runs.item(i.row(), 0).data(Qt.UserRole) for i in s.runs.selectionModel().selectedRows()] or [x["run"] for x in s.sm]
        h = {}
        for x in s.sm:
            if x["run"] in sel:
                for k, v in x["hist"].items(): h[k] = h.get(k, 0) + v
        C = s.prob.codes if s.prob else {"dead_long": 240}
        ks = sorted(k for k in h if k < C["dead_long"])
        s.fig.clear(); ax = s.fig.add_subplot(111)
        if ks:
            n = sum(h[k] for k in ks); cum, c = [], 0
            for k in ks: c += h[k]; cum.append(100 * c / n)
            ax.bar(ks, [h[k] for k in ks], color="#4c6fd8", width=0.9)
            if s.logy.isChecked(): ax.set_yscale("log")
            ax.set_xlabel("gt until steady dead state"); ax.set_ylabel("states")
            a2 = ax.twinx(); a2.plot(ks, cum, color="#c99a2e", lw=1.8); a2.set_ylim(0, 100); a2.set_ylabel("cumulative %")
            other = {LABEL.get(problems.outcome(k, C), str(k)): v for k, v in h.items() if k >= C["dead_long"] and k != C.get("pruned") and v}
            ax.set_title("runs %s: %s dead%s" % (",".join(map(str, sel)), f"{n:,}", "".join(f"; {a} {b:,}" for a, b in other.items())), fontsize=8)
        else: ax.text(0.5, 0.5, "no data yet", ha="center", va="center")
        s.cv.draw_idle()

    def go(s):
        if not s.prob or not s.path or (s.job and s.job.isRunning()): return
        g = lambda sp: None if sp.value() < 0 else sp.value()
        run = None if s.run.currentText() in ("", "all") else int(s.run.currentText())
        s.info.setText("searching ..."); s.job = Query(s.path, (s.prob, run, s.out.currentText(), g(s.gmin), g(s.gmax), s.has.text(), s.ord.currentText(), s.lim.value()))
        s.job.done.connect(s.show_rows); s.job.start()

    def show_rows(s, rows, trunc, err):
        if err: s.info.setText("error: " + err); return
        C = s.prob.codes; s.rows = rows; tb = s.res; tb.setSortingEnabled(False); tb.horizontalHeader().setSortIndicator(-1, Qt.AscendingOrder); tb.setRowCount(len(rows))   # -1: keep the query's order (a header click re-sorts)
        for i, r in enumerate(rows):
            for j, (v, t) in enumerate(((r["run"], None), (r["idx"], f"{r['idx']:,}"), (r["tower"], r["tower"]), (r["height"], None), (r["code"], describe(r["code"], r["gt"], C)), (r["gt"], None), (r["info"], r["info"]))):
                it = Num(v, t) if j != 2 and j != 6 else QTableWidgetItem(t); it.setData(Qt.UserRole + 1, i); tb.setItem(i, j, it)
                if r["code"] == C["flying"]: it.setBackground(Qt.green); it.setForeground(Qt.black)
        tb.setSortingEnabled(True); tb.resizeColumnsToContents()
        s.info.setText(f"{len(rows)} rows" + (" (truncated: more match, raise max rows or narrow the filter)" if trunc else "") + " | double-click: replay in the 3D viewer")

    def picked(s):
        return [s.rows[s.res.item(i.row(), 0).data(Qt.UserRole + 1)] for i in s.res.selectionModel().selectedRows()]

    def name(s, r): return f"{os.path.basename(s.prob.dir)}_{r['run']}_{r['idx']}"   # <problem folder>_<run>_<index>

    def menu(s, pos):
        rows = s.picked()
        if not rows: return
        m = QMenu(s); n = len(rows)
        a = m.addAction("Add as test%s (%s, trigger from the config)" % ("s (%d)" % n if n > 1 else "", s.name(rows[0]))); a.setEnabled(s.add_test is not None)
        r = m.addAction("Replay in 3D viewer"); c = m.addAction("Copy tower name(s)")
        t = m.addAction("Open stored trace (generic driver, record 'trace')")
        sl = m.addAction("Slideshow of the selected %d in the 3D viewer (Left / Right = previous / next)" % n)
        x = m.exec(s.res.viewport().mapToGlobal(pos))
        if x is sl: s.slideshow(rows)
        if x is a: s.add_tests(rows)
        elif x is r: s.replay(rows[0])
        elif x is c: QGuiApplication.clipboard().setText("\n".join(r["tower"] for r in rows))
        elif x is t: s.stored_trace(rows[0])

    def slideshow(s, rows):
        import slideshow
        items = []
        for r in rows:
            cfg = s.prob.state_cfg(r["run"], r["idx"])
            try: blocks, trig = problems.world(cfg, s.prob.state(r["run"], r["idx"]))
            except ValueError as e: return QMessageBox.critical(s, "Slideshow", f"{r['tower']}: {e}")
            items.append({"label": f"run {r['run']}  {r['tower']}  ({describe(r['code'], r['gt'], s.prob.codes)} {r['info']})".strip(), "blocks": blocks, "trig": trig, "ticks": ticks_for(r, cfg, s.prob.codes)})
        s.ss = slideshow.start(s, items, s.make_view, s.log)

    def runs_menu(s, pos):
        sel = sorted({s.runs.item(i.row(), 0).data(Qt.UserRole) for i in s.runs.selectionModel().selectedRows()})
        if not sel or not s.path: return
        m = QMenu(s); a = m.addAction("Remove the results of run%s %s from the database..." % ("s" if len(sel) > 1 else "", ", ".join(map(str, sel))))
        if m.exec(s.runs.viewport().mapToGlobal(pos)) is not a: return
        done = sum(x["done"] for x in s.sm if x["run"] in sel)
        if QMessageBox.question(s, "Remove results", f"Delete ALL stored results (chunks, notable rows, traces, checks) of run{'s' if len(sel) > 1 else ''} {', '.join(map(str, sel))} "
                                f"from\n{s.path}\n({done:,} raw indices done)?\n\nThis cannot be undone; the runs start from scratch at the next launch.",
                                QMessageBox.Yes | QMessageBox.No, QMessageBox.No) != QMessageBox.Yes: return
        try: n = remove_runs(s.path, sel)
        except Exception as e: return QMessageBox.critical(s, "Remove results", str(e))
        s.rows = []; s.res.setRowCount(0); s.refresh()
        s.info.setText(f"removed run{'s' if len(sel) > 1 else ''} {', '.join(map(str, sel))}: " + ", ".join(f"{t} {v:,}" for t, v in n.items() if v))

    def stored_trace(s, r):
        con = problems.connect(s.path)
        try: tr = problems.stored_trace(con, r["run"], r["idx"])
        finally: con.close()
        if tr is None: return QMessageBox.information(s, "Stored trace", f"no stored trace for run {r['run']} index {r['idx']} (only states that win, with record 'trace', up to win.trace_limit per run)")
        f = os.path.join(tempfile.mkdtemp(prefix="bf_trace_"), "trace.json"); json.dump(tr, open(f, "w"))
        if isinstance(tr, dict) and "ticks" in tr: s.open_view(f); s.info.setText(f"stored trace of {r['tower']}")
        else: QMessageBox.information(s, "Stored trace", f"not a umtest trace (e.g. the mock worker); saved as {f}:\n\n" + json.dumps(tr)[:1500])

    def add_tests(s, rows):
        C = s.prob.codes; made = []
        for r in rows:
            cfg = s.prob.state_cfg(r["run"], r["idx"])
            try: ok = s.add_test(s.name(r), s.prob.state(r["run"], r["idx"]), cfg["origin"], ticks_for(r, cfg, C),
                                 f"brute force {s.prob.name} run {r['run']}, index {r['idx']}, tower (bottom first) {r['tower']}: {describe(r['code'], r['gt'], C)} {r['info']}".strip(), problems.scenario_trigger(cfg))
            except ValueError as e: return QMessageBox.critical(s, "Add as test", str(e))
            made.append((s.name(r), ok))
        s.info.setText("added %d test(s): %s" % (sum(ok for _, ok in made), ", ".join(nm for nm, ok in made if ok)) + ("" if all(ok for _, ok in made) else " (others already exist)"))

    def open_row(s, ix):
        s.replay(s.rows[s.res.item(ix.row(), 0).data(Qt.UserRole + 1)])

    def replay(s, r):
        if s.rep and s.rep.isRunning(): return
        if not UMTEST.exists(): return QMessageBox.information(s, "Replay", "umtest binary missing (cd ai/lean && lake build umtest)")
        cfg = s.prob.state_cfg(r["run"], r["idx"]); t = ticks_for(r, cfg, s.prob.codes)
        try: blocks, trig = problems.world(cfg, s.prob.state(r["run"], r["idx"]))
        except ValueError as e: return QMessageBox.critical(s, "Replay", str(e))
        s.info.setText(f"replaying {r['tower']} for {t} gt ..."); s.log(f"BF results replay run {r['run']} {r['tower']}")
        s.rep = Replay(blocks, trig, t); s.rep.done.connect(lambda tr, err, tw=r["tower"]: (s.info.setText("replay failed: " + err) if not tr else (s.info.setText("viewing " + tw), s.open_view(tr)))); s.rep.start()
