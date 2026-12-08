"""GUI tab "BF post analysis": select results of a brute-force Problem's results db (like BF results, only the count is shown), then collapse
them into irreducible equivalence classes (postanalysis.py: every trigger, removal of each block, replacement of each block by every other code).
Classes table: double-click = replay the representative in the 3D viewer; the panel below shows the class statistics, its members and a dropdown
of the original results (choose one = replay it). Each analysis is saved next to the db (post/<db>__<hash>.json) and can be reopened."""
import json, os, hashlib
from PySide6.QtCore import Qt, QThread, Signal
from PySide6.QtWidgets import (QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QTableWidget, QComboBox, QSpinBox, QLineEdit, QLabel, QCheckBox,
    QFileDialog, QSplitter, QMessageBox, QProgressBar, QPlainTextEdit, QTableWidgetItem, QMenu, QAbstractItemView)
from PySide6.QtGui import QGuiApplication
import problems, postanalysis as pa
from resultstab import OUTCOMES, UMTEST, Replay, Query, Num, ro, summary_of


class Job(QThread):
    prog = Signal(str, int, int); done = Signal(object, str)
    def __init__(s, prob, rows, workers, remove, replace, cycle, ns):
        super().__init__(); s.a = (prob, rows, workers, remove, replace, cycle, ns); s.halt = False
    def run(s):
        prob, rows, w, rm, rp, cy, ns = s.a
        try: s.done.emit(pa.analyse(prob, rows, w, rm, rp, cy, ns, progress=lambda ph, d, n: s.prog.emit(ph, d, n), stop=lambda: s.halt), "")
        except InterruptedError: s.done.emit(None, "stopped")
        except Exception as e: s.done.emit(None, f"{type(e).__name__}: {e}")


class PostTab(QWidget):
    def __init__(s, open_view, log=lambda m: None, add_test=None, make_view=None):
        super().__init__(); s.open_view, s.log, s.add_test, s.make_view = open_view, log, add_test, make_view
        s.prob = s.path = None; s.rows = []; s.sel = None; s.an = None; s.q = s.job = s.rep = None
        v = QVBoxLayout(s); v.setContentsMargins(2, 2, 2, 2)
        top = QHBoxLayout(); s.pc = QComboBox(); s.pc.setMinimumWidth(220); s.pc.activated.connect(lambda _: s.load(s.pc.currentData()))
        bp = QPushButton("Open problem..."); bp.clicked.connect(s.pick_problem)
        s.lp = QLabel(); s.lp.setTextInteractionFlags(Qt.TextSelectableByMouse); b = QPushButton("Other db..."); b.clicked.connect(s.pick_db)
        for w in (QLabel("Problem:"), s.pc, bp, QLabel("  db:"), s.lp, b): top.addWidget(w)
        top.addStretch(); v.addLayout(top)
        q = QHBoxLayout()   # selection (same filters as BF results)
        s.run = QComboBox(); s.out = QComboBox(); s.out.addItems(OUTCOMES); s.out.setCurrentText("flying machine")
        s.gmin = QSpinBox(); s.gmax = QSpinBox()
        for sp in (s.gmin, s.gmax): sp.setRange(-1, 100000); sp.setSpecialValueText("any"); sp.setValue(-1)
        s.has = QLineEdit(); s.has.setPlaceholderText("tower contains (comma = all of)"); s.has.returnPressed.connect(s.select)
        s.lim = QSpinBox(); s.lim.setRange(1, 1000000); s.lim.setValue(200000)
        bs = QPushButton("Select"); bs.clicked.connect(s.select); s.nsel = QLabel("no selection")
        for t, w in (("run", s.run), ("outcome", s.out), ("gt >=", s.gmin), ("gt <=", s.gmax), ("", s.has), ("max results", s.lim)):
            if t: q.addWidget(QLabel(t))
            q.addWidget(w)
        q.addWidget(bs); q.addWidget(s.nsel, 1); v.addLayout(q)
        o = QHBoxLayout()
        s.wk = QSpinBox(); s.wk.setRange(1, os.cpu_count() or 1); s.wk.setValue(max(1, (os.cpu_count() or 2) - 1)); s.wk.setToolTip("parallel umpost processes (nice 10)")
        s.rm = QCheckBox("removal test"); s.rm.setChecked(True); s.rm.setToolTip("remove each block: still flying with the same period and displacement -> the block is useless")
        s.rp = QCheckBox("replacement test"); s.rp.setChecked(True); s.rp.setToolTip("replace each block by every other code: same period and displacement -> same class (one step)")
        s.cy = QCheckBox("same-cycle merge"); s.cy.setChecked(True); s.cy.setToolTip("machines whose runs reach the same periodic cycle (one passes through the other's state after a pre-period) are one class")
        s.ns = QCheckBox("merge N-S mirror"); s.ns.setToolTip("merge north-south mirror images (cube). NOT exact: the N-S mirror is not an engine symmetry for fire / pulse starts (only block-update starts are symmetric); east-west is always merged")
        s.ga = QPushButton("Analyse selection"); s.ga.clicked.connect(s.analyse); s.gs = QPushButton("Stop"); s.gs.setEnabled(False); s.gs.clicked.connect(s.stop)
        s.pb = QProgressBar(); s.pb.setMinimumWidth(160); s.ph = QLabel("")
        s.sv = QComboBox(); s.sv.setMinimumWidth(260); s.sv.setToolTip("saved analyses of this db"); bl = QPushButton("Open saved"); bl.clicked.connect(s.open_saved)
        for w in (QLabel("workers"), s.wk, s.rm, s.rp, s.cy, s.ns, s.ga, s.gs, s.pb, s.ph): o.addWidget(w)
        o.addStretch(); o.addWidget(QLabel("saved:")); o.addWidget(s.sv); o.addWidget(bl); v.addLayout(o)
        s.tb = ro(QTableWidget(0, 11)); s.tb.setHorizontalHeaderLabels(["class", "blocks", "period", "displacement", "representative (sandstone where any block works)", "results", "unique", "block sets", "selected", "triggers", "replaceable cells"])
        s.tb.setSortingEnabled(True); s.tb.doubleClicked.connect(s.open_class); s.tb.itemSelectionChanged.connect(s.detail)
        s.tb.setSelectionMode(QAbstractItemView.ExtendedSelection); s.tb.setContextMenuPolicy(Qt.CustomContextMenu); s.tb.customContextMenuRequested.connect(s.menu)
        s.tb.setToolTip("double-click: replay the representative in the 3D viewer (its first flying trigger); right-click: copy / add as test / slideshow")
        det = QWidget(); dl = QVBoxLayout(det); dl.setContentsMargins(0, 0, 0, 0)
        s.st = QPlainTextEdit(); s.st.setReadOnly(True)
        r = QHBoxLayout(); s.orig = QComboBox(); s.orig.setMinimumWidth(500); s.orig.activated.connect(lambda _: s.replay_orig())
        br = QPushButton("Replay result"); br.clicked.connect(s.replay_orig); bc = QPushButton("Replay representative"); bc.clicked.connect(lambda: s.open_class())
        for w in (QLabel("original results:"), s.orig, br, bc): r.addWidget(w)
        r.addStretch(); dl.addLayout(r); dl.addWidget(s.st, 1)
        sp = QSplitter(Qt.Vertical); sp.addWidget(s.tb); sp.addWidget(det); sp.setSizes([420, 260]); v.addWidget(sp, 1)
        s.info = QLabel("select results, then Analyse (double-click a class: replay its representative)"); v.addWidget(s.info)
        for f in problems.problem_files(): s.pc.addItem(os.path.relpath(f, problems.PROBLEMS), f)
        if s.pc.count(): s.load(s.pc.itemData(0))

    # ---- problem / db
    def pick_problem(s):
        p = QFileDialog.getOpenFileName(s, "Problem config", problems.PROBLEMS, "Problem (*.toml)")[0]
        if p:
            if s.pc.findData(p) < 0: s.pc.addItem(p, p)
            s.pc.setCurrentIndex(s.pc.findData(p)); s.load(p)

    def load(s, path):
        try: s.prob = problems.load(path)
        except Exception as e: s.prob = None; s.info.setText(f"bad problem file: {e}"); return
        s.path = s.prob.db; s.refresh()

    def pick_db(s):
        p = QFileDialog.getOpenFileName(s, "Results database", s.path or problems.PROBLEMS, "SQLite (*.sqlite3 *.db)")[0]
        if p: s.path = p; s.refresh()

    def refresh(s):
        s.lp.setText(s.path or "-"); s.rows = []; s.nsel.setText("no selection"); s.run.clear()
        if s.job and s.job.isRunning(): s.job.halt = True   # an analysis of the previous problem / db must not fill the table
        s.an = None; s.tb.setRowCount(0); s.orig.clear(); s.st.clear(); s.pb.setValue(0); s.ph.setText("")   # no entries of another problem / db
        if s.path and os.path.exists(s.path):
            try: s.run.addItems(["all"] + [str(x["run"]) for x in summary_of(s.path, s.prob.codes) if x["run"] in s.prob.runs])
            except Exception as e: s.info.setText(f"cannot read db: {e}")
        else: s.info.setText("no database yet")
        s.sv.clear()
        for f in pa.saved(s.path) if s.path else []: s.sv.addItem(os.path.basename(f), f)

    # ---- selection (count only)
    def select(s):
        if not s.prob or not s.path or (s.q and s.q.isRunning()): return
        g = lambda sp: None if sp.value() < 0 else sp.value()
        run = None if s.run.currentText() in ("", "all") else int(s.run.currentText())
        s.sel = {"run": run, "outcome": s.out.currentText(), "gt_min": g(s.gmin), "gt_max": g(s.gmax), "contains": s.has.text(), "limit": s.lim.value()}
        s.nsel.setText("selecting ..."); s.q = Query(s.path, (s.prob, run, s.sel["outcome"], s.sel["gt_min"], s.sel["gt_max"], s.sel["contains"], "index", s.sel["limit"]))
        s.q.done.connect(s.selected); s.q.start()

    def selected(s, rows, trunc, err):
        if err: s.nsel.setText("error: " + err); return
        s.rows = rows; runs = sorted({r["run"] for r in rows})
        s.nsel.setText(f"{len(rows):,} results selected (run{'s' if len(runs) > 1 else ''} {', '.join(map(str, runs)) or '-'})" + (" TRUNCATED: raise max results" if trunc else ""))
        why = pa.supported(s.prob, runs) if rows else None
        if why: s.info.setText(why)

    # ---- analysis
    def analyse(s):
        if not s.rows: return s.info.setText("select results first")
        why = pa.supported(s.prob, sorted({r["run"] for r in s.rows}))
        if why: return QMessageBox.information(s, "Post analysis", why)
        s.job = Job(s.prob, s.rows, s.wk.value(), s.rm.isChecked(), s.rp.isChecked(), s.cy.isChecked(), s.ns.isChecked())
        s.job.prog.connect(lambda ph, d, n: (s.pb.setRange(0, max(1, n)), s.pb.setValue(d), s.ph.setText(ph)))
        s.job.done.connect(s.finished); s.ga.setEnabled(False); s.gs.setEnabled(True); s.info.setText(f"analysing {len(s.rows):,} results ..."); s.job.start()
        s.log(f"BF post analysis: {len(s.rows)} results of {s.prob.name}")

    def stop(s):
        if s.job: s.job.halt = True

    def finished(s, a, err):
        s.ga.setEnabled(True); s.gs.setEnabled(False)
        if a is not None and a.get('problem') != s.prob.name: return   # problem changed while it ran
        if err: s.info.setText("analysis " + err); return
        f = pa.save(s.path, s.sel, a); s.refresh_saved(f); s.show_an(json.load(open(f)))

    def refresh_saved(s, cur):
        s.sv.clear()
        for f in pa.saved(s.path): s.sv.addItem(os.path.basename(f), f)
        s.sv.setCurrentIndex(max(0, s.sv.findData(cur)))

    def open_saved(s):
        f = s.sv.currentData()
        if not f: return
        try: a = json.load(open(f))
        except Exception as e: return s.info.setText(f"cannot read {f}: {e}")
        if a.get("problem") != s.prob.name: s.info.setText(f"warning: saved for problem {a.get('problem')}")
        s.show_an(a)

    def show_an(s, a):
        s.an = a; C = a["classes"]; tb = s.tb; tb.setSortingEnabled(False); tb.setRowCount(len(C))
        for i, c in enumerate(C):
            rep = c["rep"].split("."); acc = c.get("accepts", {})
            vals = [(c["id"], None), (c["blocks"], None), (c["p"], None), (",".join(map(str, c["v"])), None), (c["rep"], None), (len(c["results"]), None),
                    (c["unique"], None), (c["n_members"], None), (c["n_db_members"], None), (len(c["rep_triggers"]), None),
                    (len(acc), "; ".join(f"{rep[int(k)][:3]}: {','.join(v)}" for k, v in acc.items()))]
            for j, (val, t) in enumerate(vals):
                it = Num(val, t) if j not in (3, 4) else QTableWidgetItem(str(val)); it.setData(Qt.UserRole + 1, i); tb.setItem(i, j, it)
        tb.setSortingEnabled(True); tb.sortByColumn(0, Qt.AscendingOrder); tb.resizeColumnsToContents()
        st = a["stats"]
        s.info.setText(f"{a['n_results']:,} results -> {len(C)} irreducible classes ({a['not_reproduced']} not reproduced by umpost) | {st['block_sets_simulated']:,} block sets, "
                       f"{st['trigger_runs']:,} simulations, {st.get('cycle_merges', 0)} same-cycle merges, {st['cpu_s']} CPU-s on {st['workers']} workers ({st['wall_s']} s wall) | saved {a.get('saved', '')}")
        if C: tb.selectRow(0)

    def picked(s):
        """selected classes, in table order"""
        if not s.an: return []
        return [s.an["classes"][s.tb.item(i.row(), 0).data(Qt.UserRole + 1)] for i in sorted(s.tb.selectionModel().selectedRows(), key=lambda i: i.row())]

    def menu(s, pos):
        cl = [c for c in s.picked() if c["rep_trigger"]]
        if not cl: return
        n = len(cl); m = QMenu(s)
        cp = m.addAction("Copy representative tower code%s (%d)" % ("s" if n > 1 else "", n)); at = m.addAction("Add representative%s as test%s" % ("s" if n > 1 else "", "s" if n > 1 else ""))
        at.setEnabled(s.add_test is not None); sl = m.addAction("Slideshow of the %d representative%s in the 3D viewer (Left / Right = previous / next)" % (n, "s" if n > 1 else ""))
        x = m.exec(s.tb.viewport().mapToGlobal(pos))
        if x is cp: QGuiApplication.clipboard().setText("\n".join(c["rep"] for c in cl)); s.info.setText(f"copied {n} representative tower code(s)")
        elif x is at: s.add_tests(cl)
        elif x is sl: s.slideshow(cl)

    def add_tests(s, cl):
        run = s.an["runs"][0]; made = []
        for c in cl:
            blocks, origin, trig = pa.test_of(s.prob, run, pa.parse_rep(c["rep"]), c["rep_trigger"])
            name = f"{os.path.basename(s.prob.dir)}_post_{c['blocks']}b_p{c['p']}_{hashlib.sha1((c['rep'] + str(c['rep_trigger'])).encode()).hexdigest()[:6]}"
            ok = s.add_test(name, blocks, origin, max(100, 2 * c["p"] + 40), f"post analysis class {c['id']} representative {c['rep']} (period {c['p']}, displacement {','.join(map(str, c['v']))}), trigger {' '.join(map(str, c['rep_trigger']))}", trig)
            made.append((name, ok))
        s.info.setText("added %d test(s): %s" % (sum(ok for _, ok in made), ", ".join(nm for nm, ok in made if ok)) + ("" if all(ok for _, ok in made) else " (others already exist)"))

    def slideshow(s, cl):
        import slideshow
        run = s.an["runs"][0]; items = []
        for c in cl:
            blocks, tl = pa.world_of(s.prob, run, pa.parse_rep(c["rep"]), c["rep_trigger"])
            items.append({"label": f"class {c['id']}: {c['blocks']} blocks, p={c['p']}, v={','.join(map(str, c['v']))}, {len(c['results'])} results  {c['rep']}  [{' '.join(map(str, c['rep_trigger']))}]",
                          "blocks": blocks, "trig": tl, "ticks": max(100, 2 * c["p"] + 40)})
        s.ss = slideshow.start(s, items, s.make_view, s.log)

    def cur(s):
        r = s.tb.currentRow()
        if r < 0 or not s.an: return None
        return s.an["classes"][s.tb.item(r, 0).data(Qt.UserRole + 1)]

    def detail(s):
        c = s.cur()
        if not c: return
        R = s.an["results"]; rep = c["rep"].split(".")
        s.orig.clear()
        for j in c["results"]:
            x = R[j]; s.orig.addItem(f"run {x['run']}  {x['tower']}" + ("" if len(x["classes"]) == 1 else f"   (also in classes {', '.join(str(k) for k in x['classes'] if k != c['id'])})"), j)
        txt = [f"class {c['id']}: {c['blocks']} blocks, period {c['p']} gt, displacement {','.join(map(str, c['v']))} per period",
               f"representative: {c['rep']}",
               f"results reducing to this class: {len(c['results'])} (unique to it: {c['unique']}; the others also reduce to another class)",
               f"block sets in the class (replacement-equivalent): {c['n_members']}, of them in the selection: {c['n_db_members']}",
               f"flying triggers of the representative ({len(c['rep_triggers'])}): " + "; ".join(c["rep_triggers"]),
               "replaceable cells (other codes that keep period and displacement): " + ("; ".join(f"{rep[int(k)]} -> {','.join(v)}" for k, v in c["accepts"].items()) or "none"),
               "", "members:"] + c["members"]
        s.st.setPlainText("\n".join(txt))

    # ---- replays
    def replay(s, run, cells, trig, ticks, what):
        if s.rep and s.rep.isRunning(): return
        if not UMTEST.exists(): return QMessageBox.information(s, "Replay", "umtest binary missing (cd ai/lean && lake build umtest)")
        try: blocks, tl = pa.world_of(s.prob, run, cells, trig)
        except Exception as e: return QMessageBox.critical(s, "Replay", str(e))
        s.info.setText(f"replaying {what} ({tl}) for {ticks} gt ..."); s.log(f"BF post analysis replay {what}")
        s.rep = Replay(blocks, tl, ticks); s.rep.done.connect(lambda tr, err: (s.info.setText("replay failed: " + err) if not tr else (s.info.setText("viewing " + what), s.open_view(tr)))); s.rep.start()

    def open_class(s, _=None):
        c = s.cur()
        if not c or not c["rep_trigger"]: return
        s.replay(s.an["runs"][0], pa.parse_rep(c["rep"]), c["rep_trigger"], max(100, 2 * c["p"] + 40), f"class {c['id']} representative {c['rep']}")

    def replay_orig(s):
        c = s.cur(); j = s.orig.currentData()
        if c is None or j is None: return
        x = s.an["results"][j]; cells, tc = pa.Ctx(s.prob, [x["run"]]).parse(x["tower"])
        if tc is None: return
        s.replay(x["run"], cells, ("fire" if s.prob.runs[x["run"]].get("trigger", {}).get("kind") == "fire" else "update", *tc), max(100, 2 * c["p"] + 40), f"result {x['tower']}")
