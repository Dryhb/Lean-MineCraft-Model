"""GUI tab "BF manage" (Possible_improvements, Gui usage 1): start / watch / stop a brute-force search of a Problem.
- Problem config (problem/<name>/problem.toml): [launcher] gives the generation script, its options (form built from them),
  progress / prompt regexes; [results].db the database.
- Database panel: files and sizes, free disk, per-run breakdown (progress, simulated, pruned, flying, CPU/wall hours, stored bytes),
  `--status` output, backup copy. Read-only (the content itself is browsed in the BF results / BF extract tabs).
- Launch: memory cap (systemd MemoryMax, no swap), CPU quota, nice, script options; embedded console: output, progress bar,
  y/n answers to the script's questions, Stop = Ctrl-C (the script saves the batches in flight and pauses; start again to resume)."""
import os, re, shutil, signal, sqlite3, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import problems, ui
from PySide6.QtCore import Qt, QProcess, QProcessEnvironment, QThread, Signal, QTimer
from PySide6.QtGui import QFontDatabase, QTextCursor
from PySide6.QtWidgets import (QWidget, QVBoxLayout, QHBoxLayout, QFormLayout, QPushButton, QTableWidget, QComboBox, QSpinBox, QDoubleSpinBox,
    QCheckBox, QLabel, QLineEdit, QPlainTextEdit, QProgressBar, QFileDialog, QMessageBox, QSplitter, QGroupBox, QScrollArea, QFrame)
from resultstab import Num, ro

MAXLINES = 5000   # console history


def human(n):
    for u in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024 or u == "TB": return f"{n:.0f} {u}" if u == "B" else f"{n:.1f} {u}"
        n /= 1024


class Backup(QThread):
    done = Signal(str)
    def __init__(s, src, dst): super().__init__(); s.src, s.dst = src, dst
    def run(s):
        try:
            a = problems.connect(s.src); b = sqlite3.connect(s.dst)
            try: a.backup(b)   # consistent snapshot even while the search writes
            finally: a.close(); b.close()
            s.done.emit("")
        except Exception as e: s.done.emit(str(e))


class Console(QWidget):
    """process output with \\r progress redraws turned into a progress bar; a line edit + y/n buttons answer the script on stdin."""
    def __init__(s):
        super().__init__(); s.buf = ""; s.prog = s.prompt = None; s.send = lambda t: None
        v = QVBoxLayout(s); v.setContentsMargins(0, 0, 0, 0)
        s.out = QPlainTextEdit(); s.out.setReadOnly(True); s.out.setMaximumBlockCount(MAXLINES); s.out.setFont(QFontDatabase.systemFont(QFontDatabase.FixedFont))
        s.out.setLineWrapMode(QPlainTextEdit.NoWrap); v.addWidget(s.out, 1)
        r = QHBoxLayout(); s.bar = QProgressBar(); s.bar.setRange(0, 1000); s.bar.setFormat("%p%"); s.bar.setValue(0); s.pt = QLabel(); s.pt.setFont(s.out.font())
        r.addWidget(s.bar, 1); r.addWidget(s.pt, 2); v.addLayout(r)
        r = QHBoxLayout(); s.inp = QLineEdit(); s.inp.setPlaceholderText("input to the script (Enter sends)"); s.inp.returnPressed.connect(lambda: s.answer(s.inp.text()))
        s.yes = QPushButton("y (start)"); s.no = QPushButton("n (cancel)"); s.yes.clicked.connect(lambda: s.answer("y")); s.no.clicked.connect(lambda: s.answer("n"))
        for w in (QLabel("stdin:"), s.inp, s.yes, s.no): r.addWidget(w)
        v.addLayout(r); s.asking(False)

    def config(s, progress, prompt):
        s.prog = re.compile(progress) if progress else None; s.prompt = re.compile(prompt) if prompt else None

    def asking(s, on):
        for b in (s.yes, s.no): b.setEnabled(on); b.setStyleSheet("font-weight: bold" if on else "")

    def answer(s, t):
        s.line("> " + t); s.send(t); s.inp.clear(); s.asking(False)

    def line(s, t):
        s.out.appendPlainText(t); s.out.moveCursor(QTextCursor.End)

    def progress(s, seg):
        m = s.prog.search(seg) if s.prog else None
        if m: s.bar.setValue(int(10 * float(m.group("pct")))); s.pt.setText(m.group("text").strip())
        return bool(m)

    def feed(s, data):
        s.buf += data
        while True:
            i = min((j for j in (s.buf.find("\n"), s.buf.find("\r")) if j >= 0), default=-1)
            if i < 0: break
            seg, sep, s.buf = s.buf[:i], s.buf[i], s.buf[i + 1:]
            if s.progress(seg) or (sep == "\r" and not seg): continue
            s.line(seg)
        if s.buf and not s.progress(s.buf) and s.prompt and s.prompt.search(s.buf):   # question without newline: show it, enable y/n
            s.line(s.buf); s.buf = ""; s.asking(True)

    def flush(s):
        if s.buf and not s.progress(s.buf): s.line(s.buf)
        s.buf = ""; s.asking(False)


class ManageTab(QWidget):
    def __init__(s, log=lambda m: None):
        super().__init__(); s.log = log; s.prob = None; s.db = None; s.proc = None; s.bk = None; s.opts = {}; s.t0 = 0
        v = QVBoxLayout(s); v.setContentsMargins(2, 2, 2, 2)
        r = QHBoxLayout(); s.pc = QComboBox(); s.pc.setMinimumWidth(260); s.pc.activated.connect(lambda _: s.load(s.pc.currentData()))
        s.drv = QComboBox(); s.drv.addItem("problem's [launcher] script", "script"); s.drv.addItem("generic driver (bfdriver.py)", "bfdriver")
        s.drv.setToolTip("which program runs the search: the script of the problem's [launcher] section (e.g. pinhole.py with the Lean umbrute worker), "
                         "or the generic driver, which runs runs whose engine speaks the worker protocol (mock, lean-generic, external, gpu)")
        s.drv.activated.connect(lambda _: s.load(s.prob.path, s.drv.currentData()) if s.prob else None); s.L = None
        b = QPushButton("Open problem..."); b.clicked.connect(s.pick_problem); s.sl = QLabel(); s.sl.setTextInteractionFlags(Qt.TextSelectableByMouse)
        for w in (QLabel("Problem:"), s.pc, b, QLabel("  driver:"), s.drv, QLabel("  script:"), s.sl): r.addWidget(w)
        r.addStretch(); v.addLayout(r)
        # database panel
        g = QGroupBox("Results database"); gl = QVBoxLayout(g)
        r = QHBoxLayout(); s.dl = QLabel(); s.dl.setTextInteractionFlags(Qt.TextSelectableByMouse); s.dl.setWordWrap(True); r.addWidget(s.dl, 1)
        for t, c, tip in (("Other db...", s.pick_db, "use another database file (the script gets it with its db flag)"), ("Refresh", s.refresh, ""),
                          ("Status", s.status, "run the script's status command in the console"), ("Backup copy...", s.backup, "consistent copy of the db (safe while running)"),
                          ("Open folder", s.folder, "")):
            x = QPushButton(t); x.setToolTip(tip); x.clicked.connect(c); r.addWidget(x)
        gl.addLayout(r)
        s.runs = ro(QTableWidget(0, 12)); s.runs.setSortingEnabled(True); s.runs.sortByColumn(0, Qt.AscendingOrder)   # Qt's default indicator is descending
        s.runs.setHorizontalHeaderLabels(["run", "raw total", "done", "done %", "simulated", "pruned", "flying", "notable rows", "CPU h", "wall h", "att/s/worker", "stored"])
        gl.addWidget(s.runs, 1)
        # launch panel
        lg = QGroupBox("Launch"); ll = QVBoxLayout(lg)
        s.form = QFormLayout(); fw = QWidget(); fw.setLayout(s.form); sa = QScrollArea(); sa.setWidget(fw); sa.setWidgetResizable(True); sa.setFrameShape(QFrame.NoFrame)
        ll.addWidget(sa, 1)
        s.mem = QSpinBox(); s.mem.setRange(1, 1024); s.mem.setSuffix(" GB"); s.mem.setToolTip("systemd-run MemoryMax (and no swap): the whole search incl. workers is killed above it")
        s.cpu = QSpinBox(); s.cpu.setRange(0, 100 * (os.cpu_count() or 1)); s.cpu.setSingleStep(100); s.cpu.setSuffix(" %"); s.cpu.setSpecialValueText("no quota")
        s.cpu.setToolTip("systemd CPUQuota (100% = one thread); workers already bound the parallelism")
        s.nice = QSpinBox(); s.nice.setRange(0, 19); s.nice.setToolTip("process priority: higher = yields more to other programs")
        s.cap = QCheckBox("use systemd-run caps"); s.cap.setChecked(True); s.cap.setEnabled(bool(shutil.which("systemd-run")))
        cl = QFormLayout(); cl.addRow("memory cap", s.mem); cl.addRow("CPU quota", s.cpu); cl.addRow("nice", s.nice); cl.addRow(s.cap); ll.addLayout(cl)
        s.cmd = QLineEdit(); s.cmd.setReadOnly(True); s.cmd.setToolTip("command that Start runs"); ll.addWidget(s.cmd)
        r = QHBoxLayout(); s.go = QPushButton("Start"); s.stop = QPushButton("Stop (Ctrl-C, saves)"); s.kill = QPushButton("Kill")
        s.go.clicked.connect(s.start); s.stop.clicked.connect(s.interrupt); s.kill.clicked.connect(s.hard_kill)
        s.stop.setToolTip("SIGINT: the script finishes the batches in flight (<~1 s), saves and pauses; Start resumes"); s.kill.setToolTip("SIGKILL: last resort, may lose the last ~1 s of work")
        for w in (s.go, s.stop, s.kill): r.addWidget(w)
        s.state = QLabel("idle"); r.addWidget(s.state, 1); ll.addLayout(r)
        for w in (s.mem, s.cpu, s.nice): w.valueChanged.connect(s.preview)
        s.cap.toggled.connect(s.preview)
        s.con = Console(); s.con.send = s.write
        top = QSplitter(Qt.Horizontal); top.addWidget(g); top.addWidget(lg); top.setSizes([700, 380])
        sp = QSplitter(Qt.Vertical); sp.addWidget(top); sp.addWidget(s.con); sp.setSizes([330, 330]); v.addWidget(sp, 1)
        s.tm = QTimer(s); s.tm.timeout.connect(s.tick); s.tm.start(5000)
        for f in problems.problem_files():
            s.pc.addItem(os.path.relpath(f, problems.PROBLEMS), f)   # every problem: the generic driver runs any of them
        if s.pc.count(): s.load(s.pc.itemData(0))
        s.buttons()

    # ---- problem / options ----
    def pick_problem(s):
        p = QFileDialog.getOpenFileName(s, "Problem config", problems.PROBLEMS, "Problem (*.toml)")[0]
        if p:
            if s.pc.findData(p) < 0: s.pc.addItem(p, p)
            s.pc.setCurrentIndex(s.pc.findData(p)); s.load(p)

    def load(s, path, driver=None):
        """driver: 'script' (the problem's [launcher]) / 'bfdriver' / None = the script if the problem has one."""
        if s.running(): return QMessageBox.information(s, "Problem", "a search is running: stop it first")
        try: s.prob = problems.load(path)
        except Exception as e: s.prob = None; s.L = None; s.dl.setText(f"bad problem file: {e}"); s.buttons(); return
        if driver is None: driver = "script" if s.prob.launcher else "bfdriver"
        if driver == "script" and not s.prob.launcher: s.con.line("[config] this problem has no [launcher] section: using the generic driver"); driver = "bfdriver"
        L = s.L = s.prob.launcher if driver == "script" else problems.driver_launcher(s.prob); s.drv.setCurrentIndex(s.drv.findData(driver))
        s.sl.setText(L["script"]); s.db = s.prob.db; s.con.config(L.get("progress"), L.get("prompt"))
        s.mem.setValue(int(L.get("default_mem_gb", 6))); s.nice.setValue(int(L.get("default_nice", 10)))
        while s.form.rowCount(): s.form.removeRow(0)
        s.opts = {}
        for o in L["option"]:
            d = o.get("default"); d = max(1, (os.cpu_count() or 2) - 2) if d == "cpus-2" else d
            if o["type"] == "bool": w = QCheckBox(); w.setChecked(bool(d)); w.toggled.connect(s.preview)
            elif o["type"] == "int": w = QSpinBox(); w.setRange(int(o.get("min", -10 ** 9)), int(o.get("max", 10 ** 9))); w.setValue(int(d)); w.valueChanged.connect(s.preview)
            elif o["type"] == "float": w = QDoubleSpinBox(); w.setDecimals(2); w.setRange(float(o.get("min", 0)), float(o.get("max", 1e9))); w.setValue(float(d)); w.valueChanged.connect(s.preview)
            else: w = QLineEdit(str(d or "")); w.textChanged.connect(s.preview)
            tip = o.get("help", "") + (f"\n(filled from the run's {o['from']} when a run is chosen)" if o.get("from") else "")
            w.setToolTip(tip); s.form.addRow(o["flag"], w); s.form.labelForField(w).setToolTip(tip); s.opts[o["flag"]] = (o, w)
        if "--start-run" in s.opts: s.opts["--start-run"][1].valueChanged.connect(lambda r: s.apply_run(r) if r else None)
        s.refresh(); s.preview(); ui.apply_tips(s)

    def apply_run(s, run):
        """options with `from = "dotted.path"` take the value of that field in the run's resolved config (e.g. --tmax <- win.tmax)."""
        c = s.prob.runs.get(run) if s.prob else None
        if not c: return
        for f, (o, w) in s.opts.items():
            if not o.get("from"): continue
            v = c
            try:
                for k in o["from"].split("."): v = v[int(k)] if isinstance(v, list) else v[k]
            except (KeyError, IndexError, ValueError, TypeError): s.con.line(f"[config] run {run}: {o['from']} not found for {f}"); continue
            if isinstance(w, QCheckBox): w.setChecked(bool(v))
            elif isinstance(w, (QSpinBox, QDoubleSpinBox)): w.setValue(v)
            else: w.setText(str(v))
        s.preview()

    def args(s):
        """script arguments from the form."""
        a = []
        for f, (o, w) in s.opts.items():
            if o["type"] == "bool":
                if w.isChecked(): a.append(f)
                continue
            val = w.value() if o["type"] in ("int", "float") else w.text().strip()
            if val == o.get("omit") or val == "": continue
            a += [f, str(val)]
        L = s.L
        if L.get("db_flag") and s.db: a += [L["db_flag"], s.db]
        return a

    def command(s, script_args):
        py = [sys.executable, "-u", s.L["script"], *s.L.get("args", []), *script_args]
        if s.cap.isChecked() and s.cap.isEnabled():
            c = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={s.mem.value()}G", "-p", "MemorySwapMax=0"]
            if s.cpu.value(): c += ["-p", f"CPUQuota={s.cpu.value()}%"]
            return c + ["nice", "-n", str(s.nice.value())] + py
        return ["nice", "-n", str(s.nice.value())] + py

    def preview(s, *_):
        if s.prob and s.L: s.cmd.setText(subprocess.list2cmdline(s.command(s.args())))

    # ---- database ----
    def pick_db(s):
        p = QFileDialog.getSaveFileName(s, "Results database (new name = new db)", s.db or problems.PROBLEMS, "SQLite (*.sqlite3 *.db)", options=QFileDialog.DontConfirmOverwrite)[0]
        if p: s.db = p; s.refresh(); s.preview()

    def refresh(s):
        if not s.prob or not s.db: return
        i = problems.db_info(s.db)
        if not i["exists"]: s.dl.setText(f"{s.db}\n(does not exist yet: the script creates it)"); s.runs.setRowCount(0); return
        s.dl.setText(f"{s.db}\n{human(i['bytes'])} in {len(i['files'])} file(s) (db + WAL/SHM), last change {time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(i['mtime']))}, "
                     f"free disk {human(i['free'])}")
        try:
            con = problems.connect(s.db)
            try: rows = problems.breakdown(con, s.prob.codes)
            finally: con.close()
        except Exception as e: s.dl.setText(s.dl.text() + f"\ncannot read: {e}"); return
        tb = s.runs; tb.setSortingEnabled(False); tb.setRowCount(len(rows))
        for k, x in enumerate(rows):
            for j, (val, t) in enumerate(((x["run"], None), (x["total"], f"{x['total']:,}"), (x["done"], f"{x['done']:,}"), (x["pct"], f"{x['pct']:.1f}"), (x["sim"], f"{x['sim']:,}"),
                                          (x["pruned"], f"{x['pruned']:,}"), (x["flying"], None), (x["special"], f"{x['special']:,}"), (x["cpu_h"], f"{x['cpu_h']:.2f}"),
                                          (x["wall_h"], f"{x['wall_h']:.2f}"), (x["att_s"], f"{x['att_s']:,.0f}" if x["att_s"] else ""), (x["bytes"], human(x["bytes"])))):
                it = Num(val, t); tb.setItem(k, j, it)
                if j == 6 and val: it.setBackground(Qt.green); it.setForeground(Qt.black)
        tb.setSortingEnabled(True); h = tb.horizontalHeader(); tb.sortByColumn(h.sortIndicatorSection(), h.sortIndicatorOrder())   # keeps the user's sort; tb.resizeColumnsToContents()

    def status(s):
        if s.running(): return QMessageBox.information(s, "Status", "a search is running (its output is in the console)")
        if s.prob and s.L and s.L.get("status"): s.spawn([sys.executable, "-u", s.L["script"], *s.L.get("args", []), *s.L["status"]] + ([s.L["db_flag"], s.db] if s.L.get("db_flag") else []), "status")

    def backup(s):
        if not s.db or not os.path.exists(s.db) or (s.bk and s.bk.isRunning()): return
        b, e = os.path.splitext(s.db)
        p = QFileDialog.getSaveFileName(s, "Backup copy", f"{b}_backup_{time.strftime('%Y%m%d_%H%M')}{e}", "SQLite (*.sqlite3 *.db)")[0]
        if not p: return
        if os.path.abspath(p) == os.path.abspath(s.db): return QMessageBox.critical(s, "Backup", "choose another file than the database itself")
        s.con.line(f"[backup] {s.db} -> {p} ..."); s.bk = Backup(s.db, p)
        s.bk.done.connect(lambda err: s.con.line(f"[backup] {'failed: ' + err if err else 'done, ' + human(os.path.getsize(p))}")); s.bk.start()

    def folder(s):
        if s.db: subprocess.Popen(["xdg-open", os.path.dirname(os.path.abspath(s.db))], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    # ---- process ----
    def running(s): return s.proc is not None and s.proc.state() != QProcess.NotRunning

    def others(s):
        """other processes running the same script (e.g. started in a terminal): two writers on one db would collide."""
        try: out = subprocess.run(["pgrep", "-af", os.path.basename(s.L["script"])], capture_output=True, text=True).stdout
        except OSError: return []
        mine = s.proc.processId() if s.running() else -1
        return [l for l in out.splitlines() if l.split()[0] != str(mine) and "pgrep" not in l and "python" in l]

    def start(s):
        if not s.prob or not s.L or s.running(): return
        o = s.others()
        if o and QMessageBox.warning(s, "Start", "The script already seems to run:\n" + "\n".join(o[:5]) + "\n\nTwo searches on the same database collide. Start anyway?",
                                     QMessageBox.Yes | QMessageBox.No, QMessageBox.No) != QMessageBox.Yes: return
        s.spawn(s.command(s.args()), "search")

    def spawn(s, cmd, what):
        s.proc = p = QProcess(s); p.setProcessChannelMode(QProcess.MergedChannels); p.setWorkingDirectory(os.path.dirname(s.L["script"]))
        env = QProcessEnvironment.systemEnvironment(); env.insert("PYTHONUNBUFFERED", "1"); p.setProcessEnvironment(env)
        p.readyReadStandardOutput.connect(lambda: s.con.feed(bytes(p.readAllStandardOutput()).decode("utf-8", "replace")))
        p.finished.connect(lambda code, st, w=what: s.ended(code, st, w))
        p.errorOccurred.connect(lambda e: s.con.line(f"[{what}] process error: {e}") if e == QProcess.FailedToStart else None)
        s.con.line(f"\n[{time.strftime('%H:%M:%S')}] $ {subprocess.list2cmdline(cmd)}"); s.con.bar.setValue(0); s.con.pt.clear()
        s.what = what; s.t0 = time.time(); p.start(cmd[0], cmd[1:]); s.log(f"BF manage: {what} started"); s.buttons()

    def write(s, t):
        if s.running(): s.proc.write((t + "\n").encode())

    def interrupt(s):
        if s.running(): os.kill(s.proc.processId(), signal.SIGINT); s.con.line("[stop] Ctrl-C sent: saving the batches in flight ..."); s.state.setText("stopping ...")

    def hard_kill(s):
        if s.running() and QMessageBox.question(s, "Kill", "SIGKILL the search? (may lose the last ~1 s of work; prefer Stop)") == QMessageBox.Yes: s.proc.kill()

    def ended(s, code, st, what):
        s.con.flush(); s.con.line(f"[{time.strftime('%H:%M:%S')}] {what} ended: {'exit ' + str(code) if st == QProcess.NormalExit else 'killed/crashed'} after {time.time() - s.t0:.0f} s")
        s.log(f"BF manage: {what} ended ({code})"); s.buttons(); s.refresh()

    def buttons(s):
        r = s.running(); s.go.setEnabled(not r and bool(s.prob and s.L)); s.stop.setEnabled(r); s.kill.setEnabled(r)
        for w in [s.mem, s.cpu, s.nice, s.cap, s.pc] + [w for _, w in s.opts.values()]: w.setEnabled(not r and (w is not s.cap or bool(shutil.which("systemd-run"))))
        s.state.setText(f"running ({s.what}) since {time.strftime('%H:%M:%S', time.localtime(s.t0))}" if r else "idle")

    def tick(s):
        if s.running() and s.isVisible(): s.refresh()

    def shutdown(s, wait=15):
        """on GUI close: Ctrl-C the search and wait for it to save (it pauses; restart resumes)."""
        if not s.running(): return
        s.interrupt()
        if not s.proc.waitForFinished(wait * 1000): s.proc.kill(); s.proc.waitForFinished(3000)

