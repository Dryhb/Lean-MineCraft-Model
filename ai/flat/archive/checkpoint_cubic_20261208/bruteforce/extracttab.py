"""GUI tab "BF extract" (Possible_improvements, Gui usage 3): from a finished brute-force search (results DB, read-only),
pick interesting candidates (every notable outcome + N random others per run) and write a small, shareable file with the fully
built states (constant blocks + tower + trigger, from the Problem config). Extract files can be reopened here: add as tests, replay."""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import problems
from resultstab import Replay, UMTEST, Num, ro   # replay with umtest + table helpers of the BF results tab
from PySide6.QtCore import Qt, QThread, Signal
from PySide6.QtGui import QGuiApplication
from PySide6.QtWidgets import (QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QTableWidget, QTableWidgetItem, QComboBox, QSpinBox, QLineEdit,
    QLabel, QCheckBox, QFileDialog, QAbstractItemView, QSplitter, QMessageBox, QMenu)

NOTABLE = ("flying", "undecided", "out_of_scope", "dead_long")   # outcome names of [results].codes kept in table `special`


class Select(QThread):
    done = Signal(object, str)
    def __init__(s, prob, db, runs, notable, n, seed):
        super().__init__(); s.a = (prob, db, runs, notable, n, seed)
    def run(s):
        prob, db, runs, notable, n, seed = s.a
        try:
            con = problems.connect(db)
            try: cs = problems.build(prob, problems.select(con, prob, runs, notable, n, seed))
            finally: con.close()
            s.done.emit(cs, "")
        except Exception as e:
            s.done.emit([], f"{type(e).__name__}: {e}")


class ExtractTab(QWidget):
    """open_view(trace_path) and add_test(name, blocks, origin, max_ticks, text, trigger_at) come from the main window."""
    def __init__(s, open_view, log=lambda m: None, add_test=None):
        super().__init__(); s.open_view, s.log, s.add_test = open_view, log, add_test
        s.prob = s.db = None; s.dbp = {}; s.cands = []; s.ctx = {}; s.src = ""; s.job = s.rep = None
        v = QVBoxLayout(s); v.setContentsMargins(2, 2, 2, 2)
        r1 = QHBoxLayout(); s.pc = QComboBox(); s.pc.setMinimumWidth(260); s.pc.activated.connect(lambda _: s.load(s.pc.currentData()))
        b = QPushButton("Open problem..."); b.clicked.connect(s.pick_problem); s.dl = QLabel(); b2 = QPushButton("Other db..."); b2.clicked.connect(s.pick_db)
        b3 = QPushButton("Reload"); b3.clicked.connect(lambda: s.load(s.prob.path if s.prob else s.pc.currentData()))
        for w in (QLabel("Problem:"), s.pc, b, QLabel("  results db:"), s.dl, b2, b3): r1.addWidget(w)
        r1.addStretch(); v.addLayout(r1)
        s.runs = ro(QTableWidget(0, 8)); s.runs.setHorizontalHeaderLabels(["use", "run", "blocks", "lmax", "done %", "flying", "prunes", "config vs db"])
        s.runs.setSelectionMode(QAbstractItemView.NoSelection)
        r2 = QHBoxLayout(); r2.addWidget(QLabel("Keep every:")); s.nb = {}
        for n in NOTABLE:
            c = QCheckBox(n.replace("_", " ")); c.setChecked(n == "flying"); s.nb[n] = c; r2.addWidget(c)
        s.nr = QSpinBox(); s.nr.setRange(0, 100000); s.nr.setValue(10); s.seed = QSpinBox(); s.seed.setRange(0, 10 ** 9)
        s.note = QLineEdit(); s.note.setPlaceholderText("note stored in the file")
        for t, w in (("+ random others per run:", s.nr), ("seed", s.seed)): r2.addWidget(QLabel(t)); r2.addWidget(w)
        r2.addWidget(s.note, 1)
        r3 = QHBoxLayout()
        for t, c, tip in (("Preview", s.preview, "select the candidates (read-only on the db)"), ("Export...", s.export, "write the previewed candidates to a JSON extract file"),
                          ("Open extract...", s.open_extract, "view an extract file (e.g. from GitHub): add as tests, replay")):
            x = QPushButton(t); x.setToolTip(tip); x.clicked.connect(c); r3.addWidget(x)
        s.info = QLabel("pick a problem"); r3.addWidget(s.info, 1)
        s.res = ro(QTableWidget(0, 8)); s.res.setHorizontalHeaderLabels(["run", "index", "tower (bottom first)", "outcome", "gt", "pick", "max ticks", "info"])
        s.res.setSortingEnabled(True); s.res.setSelectionMode(QAbstractItemView.ExtendedSelection); s.res.setContextMenuPolicy(Qt.CustomContextMenu)
        s.res.customContextMenuRequested.connect(s.menu); s.res.doubleClicked.connect(lambda ix: s.replay(s.row(ix.row()))); s.res.setToolTip("double-click: replay in the 3D viewer; right-click: add as test")
        top = QWidget(); tl = QVBoxLayout(top); tl.setContentsMargins(0, 0, 0, 0); tl.addWidget(s.runs); tl.addLayout(r2); tl.addLayout(r3)
        sp = QSplitter(Qt.Vertical); sp.addWidget(top); sp.addWidget(s.res); sp.setSizes([260, 420]); v.addWidget(sp, 1)
        for f in problems.problem_files(): s.pc.addItem(os.path.relpath(f, problems.PROBLEMS), f)
        if s.pc.count(): s.load(s.pc.itemData(0))

    # ---- problem / db ----
    def pick_problem(s):
        p = QFileDialog.getOpenFileName(s, "Problem config", problems.PROBLEMS, "Problem (*.toml)")[0]
        if p:
            if s.pc.findData(p) < 0: s.pc.addItem(p, p)
            s.pc.setCurrentIndex(s.pc.findData(p)); s.load(p)

    def pick_db(s):
        p = QFileDialog.getOpenFileName(s, "Results database", os.path.dirname(s.db or problems.PROBLEMS), "SQLite (*.sqlite3 *.db)")[0]
        if p: s.db = p; s.load_db()

    def load(s, path):
        if not path: return
        try: s.prob = problems.load(path)
        except Exception as e: s.prob = None; s.info.setText(f"bad problem file: {e}"); return
        s.db = s.prob.db; s.load_db()

    def load_db(s):
        s.dl.setText(s.db or "-"); s.dbp = {}
        if s.db and os.path.exists(s.db):
            try:
                con = problems.connect(s.db)
                try: s.dbp = problems.db_runs(con)
                finally: con.close()
                fl = {x["run"]: x["flying"] for x in problems.breakdown_of(s.db, s.prob.codes)}   # cached, preloaded by gui.py
            except Exception as e: s.info.setText(f"cannot read db: {e}"); fl = {}
        else: fl = {}
        tb = s.runs; tb.setRowCount(len(s.prob.runs)); ok = 0
        for i, (r, c) in enumerate(sorted(s.prob.runs.items())):
            p, tot, done = s.dbp.get(r, (None, 0, 0)); bad = s.prob.check_db(r, p) if p else ["not in db"]
            cb = QTableWidgetItem(); cb.setFlags(Qt.ItemIsUserCheckable | Qt.ItemIsEnabled); cb.setCheckState(Qt.Checked if p and not bad else Qt.Unchecked); tb.setItem(i, 0, cb)
            for j, val in enumerate((r, ",".join(c["alphabet"]), c.get("lmax"), round(100 * done / tot, 1) if tot else None, fl.get(r, 0),
                                     ",".join(c.get("prune", [])) + (" *" if c.get("prune_note") else ""), "; ".join(bad) or "ok"), 1):
                it = Num(val, "" if val is None else str(val)); tb.setItem(i, j, it)
                if j == 6 and c.get("prune_note"): it.setToolTip(c["prune_note"])
                if j == 7 and bad: it.setForeground(Qt.red)
            ok += bool(p and not bad)
        tb.resizeColumnsToContents()
        s.info.setText(f"{s.prob.name}: {len(s.prob.runs)} runs, {ok} match the db" + ("" if s.dbp else " (no db)"))

    # ---- select / export ----
    def preview(s):
        if not s.prob or not s.dbp or (s.job and s.job.isRunning()): return
        runs = [s.runs.item(i, 1).data(Qt.UserRole) for i in range(s.runs.rowCount()) if s.runs.item(i, 0).checkState() == Qt.Checked]
        if not runs: return s.info.setText("tick at least one run")
        s.info.setText("selecting ..."); s.job = Select(s.prob, s.db, runs, [n for n, c in s.nb.items() if c.isChecked()], s.nr.value(), s.seed.value())
        s.job.done.connect(s.selected); s.job.start()

    def selected(s, cs, err):
        if err: return s.info.setText("error: " + err)
        s.src = "db"; s.base = os.path.basename(s.prob.dir); s.ctx = {r: s.prob.runs[r] for r in {c["run"] for c in cs}}; s.fill(cs)

    def export(s):
        if s.src != "db" or not s.cands: return QMessageBox.information(s, "Export", "Preview candidates from a database first")
        d = os.path.join(s.prob.dir, "extracts"); os.makedirs(d, exist_ok=True)
        p = QFileDialog.getSaveFileName(s, "Export extract", os.path.join(d, time.strftime("%Y%m%d_%H%M") + ".json"), "JSON (*.json)")[0]
        if not p: return
        n = problems.write_extract(p, s.prob, s.cands, {r: v[0] for r, v in s.dbp.items()}, s.note.text())
        s.info.setText(f"wrote {len(s.cands)} candidates, {n / 1024:.0f} KB: {p}"); s.log(f"BF extract: {len(s.cands)} candidates -> {p}")

    def open_extract(s):
        p = QFileDialog.getOpenFileName(s, "Extract file", os.path.join(s.prob.dir, "extracts") if s.prob else problems.PROBLEMS, "JSON (*.json)")[0]
        if not p: return
        try: h, cs = problems.read_extract(p)
        except Exception as e: return QMessageBox.critical(s, "Open extract", str(e))
        s.src = "file"; s.base = os.path.basename(os.path.dirname(h["problem"]["file"])) or "bf"; s.ctx = {int(r): c for r, c in h["runs"].items()}; s.fill(cs)
        s.info.setText(f"extract {os.path.basename(p)}: problem {h['problem']['name']}, {len(cs)} candidates, created {h.get('created')}" + (f", note: {h['note']}" if h.get("note") else ""))

    def fill(s, cs):
        s.cands = cs; tb = s.res; tb.setSortingEnabled(False); tb.horizontalHeader().setSortIndicator(-1, Qt.AscendingOrder); tb.setRowCount(len(cs))   # -1: keep the query's order (a header click re-sorts)
        for i, c in enumerate(cs):
            for j, (v, t) in enumerate(((c["run"], None), (c["idx"], f"{c['idx']:,}"), (c["tower"], c["tower"]), (c["outcome"], c["outcome"]), (c["gt"], None), (c["pick"], c["pick"]),
                                        (c["max_ticks"], None), (c["info"], c["info"]))):
                it = Num(v, t); it.setData(Qt.UserRole + 1, i); tb.setItem(i, j, it)
                if c["outcome"] == "flying": it.setBackground(Qt.green); it.setForeground(Qt.black)
        tb.setSortingEnabled(True); tb.resizeColumnsToContents()
        if s.src == "db": s.info.setText(f"{len(cs)} candidates ({sum(c['pick'] == 'notable' for c in cs)} notable, {sum(c['pick'] == 'random' for c in cs)} random) | Export... to save")

    # ---- per row ----
    def row(s, i): return s.cands[s.res.item(i, 0).data(Qt.UserRole + 1)]
    def name(s, c): return f"{s.base}_{c['run']}_{c['idx']}"   # test name = <problem folder>_<run>_<index> (pinhole_6_123)

    def menu(s, pos):
        rows = [s.row(i.row()) for i in s.res.selectionModel().selectedRows()]
        if not rows: return
        m = QMenu(s); a = m.addAction(f"Add as test{'s (%d)' % len(rows) if len(rows) > 1 else ''}"); a.setEnabled(s.add_test is not None)
        r = m.addAction("Replay in 3D viewer"); cp = m.addAction("Copy state(s)")
        x = m.exec(s.res.viewport().mapToGlobal(pos))
        if x is a: s.add_tests(rows)
        elif x is r: s.replay(rows[0])
        elif x is cp: QGuiApplication.clipboard().setText("\n\n".join(f"# run {c['run']} idx {c['idx']} {c['outcome']}\n" + "\n".join(problems.bstr(b) for b in c["blocks"]) for c in rows))

    def add_tests(s, rows):
        made = []
        for c in rows:
            cfg = {**s.ctx[c["run"]], "trigger": c["trigger"]} if "trigger" in c else s.ctx[c["run"]]   # shapes: per-state trigger
            try: ok = s.add_test(s.name(c), c["blocks"], cfg["origin"], c["max_ticks"], f"brute force run {c['run']}, index {c['idx']}, tower {c['tower']}: {c['outcome']} gt={c['gt']} {c['info']}".strip(), problems.scenario_trigger(cfg))
            except ValueError as e: return QMessageBox.critical(s, "Add as test", str(e))
            made.append((s.name(c), ok))
        s.info.setText("added %d test(s)%s" % (sum(ok for _, ok in made), "" if all(ok for _, ok in made) else " (others already exist)"))

    def replay(s, c):
        if s.rep and s.rep.isRunning(): return
        if not os.path.exists(UMTEST): return QMessageBox.information(s, "Replay", "umtest binary missing (cd ai/lean && lake build umtest)")
        try: blocks, pl = problems.world({**s.ctx[c["run"]], "trigger": c["trigger"]} if "trigger" in c else s.ctx[c["run"]], c["blocks"])
        except ValueError as e: return QMessageBox.critical(s, "Replay", str(e))
        s.info.setText(f"replaying {c['tower']} for {c['max_ticks']} gt ..."); s.log(f"BF extract replay run {c['run']} {c['tower']}")
        s.rep = Replay(blocks, pl, c["max_ticks"])
        s.rep.done.connect(lambda tr, err, t=c["tower"]: s.info.setText("replay failed: " + err) if not tr else (s.info.setText("viewing " + t), s.open_view(tr)))
        s.rep.start()
