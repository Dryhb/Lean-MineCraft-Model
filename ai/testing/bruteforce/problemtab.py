"""GUI tab "BF problems" (Possible_improvements, Gui usage 2): define brute-force Problems and their Runs, saved as
problem/<name>/problem.toml (format um-bf-problem/1, problems.py). Editing only: the search is started in BF manage (launch hook),
results are browsed in BF results / BF extract.
- Problem: name, title, description, results db + outcome codes; Defaults (every run field); Alphabets (code -> block state, model
  block set only); Prunes (P/H status); Launcher (generation script + its options).
- Runs: add / copy / remove / reorder; each field is inherited (defaults <- `extends` chain) or overridden (checkbox), `depends` +
  `new` (must_extend, "auto" from the dependencies' block states); geometry, constant blocks (import litematic / test case), trigger,
  win condition, records, prunes, engine (registry problems.ENGINES: umbrute via pinhole.py, protocol engines via bfdriver.py).
- Live validation (problems.validate), preview of a state (3D viewer) and one sample simulation (umtest) of any index."""
import copy, os, random, shutil, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import difflib, problems, ui
from resultstab import Replay, UMTEST, Num
from PySide6.QtCore import Qt, QTimer, Signal, QSettings
from PySide6.QtGui import QColor, QFontDatabase, QKeySequence, QShortcut
from PySide6.QtWidgets import (QWidget, QVBoxLayout, QHBoxLayout, QFormLayout, QGridLayout, QPushButton, QTableWidget, QTableWidgetItem, QComboBox, QSpinBox,
    QCheckBox, QLabel, QLineEdit, QPlainTextEdit, QFileDialog, QMessageBox, QSplitter, QGroupBox, QScrollArea, QFrame, QTreeWidget, QTreeWidgetItem,
    QStackedWidget, QListWidget, QListWidgetItem, QDialog, QDialogButtonBox, QInputDialog, QAbstractItemView, QHeaderView)

sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools")); import litematic
CASES = os.path.join(os.path.dirname(HERE), "cases")
HEADER = ("# Brute-force Problem config (format um-bf-problem/1), written by the GUI tab 'BF problems' (bruteforce/problemtab.py).\n"
          "# Semantics: ai/testing/README.md 'BF problems tab' and bruteforce/problems.py. Previous version: problem.toml.bak")
CODES = {"dead": "0..239 (= gt until dead)", "dead_long": 240, "flying": 250, "loop_in_place": 251, "undecided": 252, "out_of_scope": 253, "pruned": 255}
FIELD_DEFAULTS = {"alphabet_set": "", "alphabet": [], "new": [], "lmax": 8, "origin": [0, 64, 0], "placement": "silent", "constant": [], "record": ["gt", "period", "t0", "velocity"],
                  "prune": [], "prune_note": "", "geometry": {"kind": "column", "start": [0, 1, 0], "dir": [0, 1, 0], "encoding": "varlen-base-k", "trailing_air": False},
                  "trigger": {"kind": "pulse", "block": "redstone_block", "at": [0, -1, 0], "placed_before_tick": 1, "removed_after_tick": 1},
                  "win": {"kind": "flying", "tmax": 400}, "model": {"engine": "lean-generic", "version": ""}, "world": {}, "budget": {}}
COLORS = {"error": "#f7b5b5", "warning": "#ffd9a0", "info": "#d8e8ff"}


def template(name):
    return {"problem": {"name": name, "title": name, "description": "", "format": "um-bf-problem/1"},
            "results": {"db": "results.sqlite3", "run_key": "run", "codes": dict(CODES)},
            "defaults": dict(copy.deepcopy({k: FIELD_DEFAULTS[k] for k in ("origin", "placement", "constant", "trigger", "geometry", "win", "model", "record", "lmax", "prune")}),
                             alphabet_set="A", alphabet=["od", "ou"]),
            "alphabets": {"A": {"ou": "observer[facing=up]", "od": "observer[facing=down]"}}, "prunes": {}, "run": []}


# ---------------------------------------------------------------- small widgets (get / set / changed)
class XYZ(QWidget):
    changed = Signal()
    def __init__(s, lo=-4096, hi=4096):
        super().__init__(); h = QHBoxLayout(s); h.setContentsMargins(0, 0, 0, 0); s.sp = []
        for a in "xyz":
            b = QSpinBox(); b.setRange(lo, hi); b.setPrefix(a + " "); b.valueChanged.connect(s.changed); h.addWidget(b); s.sp.append(b)
    def get(s): return [b.value() for b in s.sp]
    def set(s, v):
        for b, x in zip(s.sp, list(v or [0, 0, 0]) + [0, 0, 0]): b.blockSignals(True); b.setValue(int(x)); b.blockSignals(False)


class CheckList(QWidget):
    """checkable items; ordered=True adds up/down (order = digit order)."""
    changed = Signal()
    def __init__(s, ordered=False, extra=()):
        super().__init__(); v = QHBoxLayout(s); v.setContentsMargins(0, 0, 0, 0); s.lw = QListWidget(); s.lw.setMaximumHeight(130); v.addWidget(s.lw, 1)
        s.lw.itemChanged.connect(lambda _: s.changed.emit()); s.tips = {}; s.ordered = ordered
        col = QVBoxLayout()
        if ordered:
            for t, d in (("up", -1), ("down", 1)): b = QPushButton(t); b.clicked.connect(lambda _=0, d=d: s.move(d)); col.addWidget(b)
        for t, c in extra: b = QPushButton(t); b.clicked.connect(c); col.addWidget(b)
        col.addStretch(); v.addLayout(col)
    def items(s, all_, checked):
        s.lw.blockSignals(True); s.lw.clear()
        for a in list(dict.fromkeys(list(checked) + list(all_) if s.ordered else list(all_) + list(checked))):   # ordered: the checked order is the value
            it = QListWidgetItem(a); it.setFlags(Qt.ItemIsUserCheckable | Qt.ItemIsEnabled | Qt.ItemIsSelectable); it.setCheckState(Qt.Checked if a in checked else Qt.Unchecked)
            if a not in all_: it.setForeground(Qt.red); it.setToolTip("not available here")
            else: it.setToolTip(s.tips.get(a, ""))
            s.lw.addItem(it)
        s.lw.blockSignals(False)
    def get(s): return [s.lw.item(i).text() for i in range(s.lw.count()) if s.lw.item(i).checkState() == Qt.Checked]
    def move(s, d):
        i = s.lw.currentRow(); j = i + d
        if i < 0 or not 0 <= j < s.lw.count(): return
        it = s.lw.takeItem(i); s.lw.insertItem(j, it); s.lw.setCurrentRow(j); s.changed.emit()


class BlockPicker(QDialog):
    """block id (the model's block set) + its properties -> 'id[k=v,...]' (default property values omitted)."""
    def __init__(s, parent, current="observer[facing=up]"):
        super().__init__(parent); s.setWindowTitle("Block state"); f = QFormLayout(s); s.id = QComboBox(); s.id.addItems(sorted(problems.BLOCK_PROPS)); f.addRow("block", s.id)
        s.pf = QFormLayout(); w = QWidget(); w.setLayout(s.pf); f.addRow(w); s.out = QLabel(); f.addRow("state", s.out); s.props = {}
        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel); bb.accepted.connect(s.accept); bb.rejected.connect(s.reject); f.addRow(bb)
        try: n, p = problems.parse_block(current)
        except ValueError: n, p = "observer", {}
        s.id.currentTextChanged.connect(lambda t: s.build(t, {})); s.id.setCurrentText(n if n in problems.BLOCK_PROPS else "observer"); s.build(s.id.currentText(), p)
    def build(s, n, p):
        while s.pf.rowCount(): s.pf.removeRow(0)
        s.props = {}
        for k, vals in problems.BLOCK_PROPS[n].items():
            c = QComboBox(); c.addItems(vals); c.setCurrentText(p.get(k, vals[0])); c.currentTextChanged.connect(s.show); s.pf.addRow(k, c); s.props[k] = (c, vals[0])
        s.show()
    def value(s):
        p = {k: c.currentText() for k, (c, d) in s.props.items() if c.currentText() != d}
        return s.id.currentText() + ("[" + ",".join(f"{k}={v}" for k, v in p.items()) + "]" if p else "")
    def show(s, *_):
        if hasattr(s, "out"): s.out.setText(s.value())


def pick_block(parent, cur):
    d = BlockPicker(parent, cur); return d.value() if d.exec() else None


class GeometryW(QWidget):
    changed = Signal()
    def __init__(s):
        super().__init__(); f = QFormLayout(s); f.setContentsMargins(0, 0, 0, 0); s.extra = {}
        s.kind = QComboBox(); s.kind.addItems(problems.GEOMETRIES); s.start = XYZ(); s.dir = XYZ(-1, 1); s.cells = QPlainTextEdit(); s.cells.setMaximumHeight(80)
        s.cells.setPlaceholderText("one slot per line: x,y,z (relative to origin), filled in order"); s.enc = QComboBox(); s.enc.addItems(problems.ENCODINGS); s.ta = QCheckBox("trailing air allowed (varlen)")
        s.comp = QSpinBox(); s.comp.setRange(1, 64); s.comp.setToolTip("shapes: number of face-connected components (type A = 1, B = 2, ...)")
        s.gap = QSpinBox(); s.gap.setRange(0, 16); s.gap.setToolTip("shapes: max air cells between two linked components along the viewing axis (x or z)")
        s.sizes = QComboBox(); s.sizes.addItems(["up_to", "exact"]); s.sizes.setToolTip("shapes: up_to = every sub-multiset of the budget (smaller machines too); exact = the whole budget only")
        s.fac = CheckList(); s.fac.setToolTip("shapes: facings a piston may take (all 6 = no restriction)")
        for t, w in (("kind", s.kind), ("start", s.start), ("dir", s.dir), ("cells", s.cells), ("encoding", s.enc), ("", s.ta), ("components", s.comp), ("gap", s.gap), ("sizes", s.sizes), ("piston facings", s.fac)): f.addRow(t, w)
        for w in (s.comp.valueChanged, s.gap.valueChanged, s.sizes.currentTextChanged, s.fac.changed): w.connect(lambda *_: s.changed.emit())
        s.kind.setToolTip("\n".join(f"{k}: {v}" for k, v in problems.GEOMETRIES.items())); s.enc.setToolTip("\n".join(f"{k}: {v}" for k, v in problems.ENCODINGS.items()))
        for w in (s.kind.currentTextChanged, s.start.changed, s.dir.changed, s.cells.textChanged, s.enc.currentTextChanged, s.ta.toggled): w.connect(lambda *_: (s.vis(), s.changed.emit()))
    def vis(s):
        k = s.kind.currentText(); col = k == "column"; sh = k == "shapes"
        for w in (s.start, s.dir): w.setEnabled(col)
        s.cells.setEnabled(k == "cells"); s.ta.setEnabled(not sh)
        for w in (s.comp, s.gap, s.sizes, s.fac): w.setEnabled(sh)
    def get(s):
        d = dict(s.extra); d.update(kind=s.kind.currentText(), encoding=s.enc.currentText(), trailing_air=s.ta.isChecked())
        if d["kind"] == "shapes":
            d.update(components=s.comp.value(), gap=s.gap.value(), sizes=s.sizes.currentText())
            fa = s.fac.get(); d.pop("facings", None)
            if fa and len(fa) < 6: d["facings"] = fa   # all 6 = default (key absent)
            for k in ("cells", "start", "dir", "trailing_air"): d.pop(k, None)
            return d
        for k in ("components", "gap", "sizes", "facings"): d.pop(k, None)
        if d["kind"] == "column": d.update(start=s.start.get(), dir=s.dir.get()); d.pop("cells", None)
        else:
            cells = []
            for l in s.cells.toPlainText().splitlines():
                try: cells.append([int(x) for x in l.replace(" ", "").split(",")][:3])
                except ValueError: pass
            d["cells"] = [c for c in cells if len(c) == 3]; d.pop("start", None); d.pop("dir", None)
        return d
    def set(s, v):
        v = v or {}; s.extra = dict(v)
        for w in (s.kind, s.enc, s.ta, s.cells, s.comp, s.gap, s.sizes): w.blockSignals(True)
        s.comp.setValue(int(v.get("components", 1))); s.gap.setValue(int(v.get("gap", 1))); s.sizes.setCurrentText(v.get("sizes", "up_to"))
        s.fac.blockSignals(True); F = ["down", "up", "north", "south", "west", "east"]; s.fac.items(F, v.get("facings") or F); s.fac.blockSignals(False)
        s.kind.setCurrentText(v.get("kind", "column")); s.enc.setCurrentText(v.get("encoding", "varlen-base-k")); s.ta.setChecked(bool(v.get("trailing_air", False)))
        s.start.set(v.get("start", [0, 1, 0])); s.dir.set(v.get("dir", [0, 1, 0])); s.cells.setPlainText("\n".join(",".join(map(str, c)) for c in v.get("cells", [])))
        for w in (s.kind, s.enc, s.ta, s.cells, s.comp, s.gap, s.sizes): w.blockSignals(False)
        s.vis()


class WorldW(QWidget):
    """[world]: restricted box (size, corner `at` relative to origin) or unrestricted (empty table)."""
    changed = Signal()
    def __init__(s):
        super().__init__(); f = QFormLayout(s); f.setContentsMargins(0, 0, 0, 0)
        s.on = QCheckBox("restricted (blocks leaving the box end the state: out_of_world)"); s.size = XYZ(1, 4096); s.at = XYZ()
        s.size.setToolTip("world box size per axis"); s.at.setToolTip("world box min corner, relative to origin (shapes: placements are centred in the box)")
        for t, w in (("", s.on), ("size", s.size), ("corner (at)", s.at)): f.addRow(t, w)
        s.on.toggled.connect(lambda *_: (s.vis(), s.changed.emit())); s.size.changed.connect(s.changed); s.at.changed.connect(s.changed); s.setToolTip(problems.WORLD)
    def vis(s):
        for w in (s.size, s.at): w.setEnabled(s.on.isChecked())
    def get(s): return {"size": s.size.get(), "at": s.at.get()} if s.on.isChecked() else {}
    def set(s, v):
        v = v or {}
        for w in (s.on, s.size, s.at): w.blockSignals(True)
        s.on.setChecked(bool(v)); s.size.set(v.get("size", [16, 16, 16])); s.at.set(v.get("at", [-8, -8, -8]))
        for w in (s.on, s.size, s.at): w.blockSignals(False)
        s.vis()


class BudgetW(QWidget):
    """[budget]: max blocks per alphabet code (-1 = no limit). geometry shapes: the blocks to place."""
    changed = Signal()
    def __init__(s):
        super().__init__(); s.g = QGridLayout(s); s.g.setContentsMargins(0, 0, 0, 0); s.sp = {}; s.setToolTip(problems.BUDGET)
    def set_codes(s, codes, v):
        while s.g.count(): w = s.g.takeAt(0).widget(); w and w.deleteLater()
        s.sp = {}
        for i, c in enumerate(codes):
            b = QSpinBox(); b.setRange(-1, 999); b.setSpecialValueText("no limit"); b.setValue(int((v or {}).get(c, -1))); b.setPrefix(f"{c}: ")
            b.valueChanged.connect(s.changed); s.g.addWidget(b, i // 4, i % 4); s.sp[c] = b
    def get(s): return {c: b.value() for c, b in s.sp.items() if b.value() >= 0}


class ConstantW(QWidget):
    """required blocks (relative to origin): table + pick / import from a litematic or a test case's start.litematic."""
    changed = Signal()
    def __init__(s):
        super().__init__(); v = QVBoxLayout(s); v.setContentsMargins(0, 0, 0, 0)
        s.tb = QTableWidget(0, 4); s.tb.setHorizontalHeaderLabels(["x", "y", "z", "block state"]); s.tb.horizontalHeader().setStretchLastSection(True); s.tb.setMaximumHeight(170)
        s.tb.itemChanged.connect(lambda _: s.changed.emit()); s.tb.cellDoubleClicked.connect(lambda r, c: s.pick(r) if c == 3 else None); v.addWidget(s.tb)
        h = QHBoxLayout()
        for t, c in (("Add", s.add), ("Remove", s.remove), ("Pick block...", lambda: s.pick(s.tb.currentRow())), ("Import litematic...", s.imp_file), ("Import test case...", s.imp_case), ("Clear", s.clear)):
            b = QPushButton(t); b.clicked.connect(c); h.addWidget(b)
        v.addLayout(h); s.note = QLabel(""); v.addWidget(s.note)
    def row(s, x, y, z, b):
        r = s.tb.rowCount(); s.tb.insertRow(r)
        for j, t in enumerate((x, y, z, b)): s.tb.setItem(r, j, QTableWidgetItem(str(t)))
        why = problems.block_ok(str(b)); s.tb.item(r, 3).setBackground(QColor(COLORS["error"]) if why else QColor(0, 0, 0, 0)); s.tb.item(r, 3).setToolTip(why or "double-click: block picker")
    def get(s):
        out = []
        for r in range(s.tb.rowCount()):
            try: out.append({"at": [int(s.tb.item(r, j).text()) for j in range(3)], "block": s.tb.item(r, 3).text().strip()})
            except (ValueError, AttributeError): pass
        return out
    def set(s, v):
        s.tb.blockSignals(True); s.tb.setRowCount(0)
        for b in v or []: s.row(*b["at"], b["block"])
        s.tb.blockSignals(False)
    def add(s): s.tb.blockSignals(True); s.row(0, 0, 0, "glass"); s.tb.blockSignals(False); s.changed.emit()
    def remove(s):
        for r in sorted({i.row() for i in s.tb.selectedIndexes()}, reverse=True): s.tb.removeRow(r)
        s.changed.emit()
    def clear(s): s.tb.setRowCount(0); s.changed.emit()
    def pick(s, r):
        if r < 0: return
        b = pick_block(s, s.tb.item(r, 3).text())
        if b: s.tb.item(r, 3).setText(b); s.set(s.get()); s.changed.emit()
    def imp(s, path):
        try: bl = litematic.read(path)
        except Exception as e: return QMessageBox.critical(s, "Import", f"{path}: {e}")
        if not bl: return
        txt = ", ".join(f"{b[0]} {b[1]} {b[2]} {b[3]}" for b in bl[:6])
        o, ok = QInputDialog.getText(s, "Import", f"{len(bl)} blocks ({txt}...).\nSchematic coordinates of the run origin (x,y,z) - subtracted from every block:", text="0,0,0")
        if not ok: return
        try: ox, oy, oz = (int(x) for x in o.split(","))
        except ValueError: return
        cur = s.get(); bad = []
        for x, y, z, n, p in bl:
            st = n + ("[" + ",".join(f"{k}={v}" for k, v in sorted(p.items()) if v != problems.BLOCK_PROPS.get(n, {}).get(k, [None])[0]) + "]" if p else "")
            st = st.replace("[]", "")
            if problems.block_ok(st): bad.append(st)
            cur.append({"at": [x - ox, y - oy, z - oz], "block": st})
        s.set(cur); s.changed.emit(); s.note.setText(f"imported {len(bl)} blocks from {os.path.basename(path)}" + (f"; {len(bad)} outside the model's block set (red)" if bad else ""))
    def imp_file(s):
        p = QFileDialog.getOpenFileName(s, "Constant blocks from a litematic", CASES, "Litematic (*.litematic)")[0]
        if p: s.imp(p)
    def imp_case(s):
        cs = sorted(d for d in os.listdir(CASES) if os.path.exists(os.path.join(CASES, d, "start.litematic"))) if os.path.isdir(CASES) else []
        n, ok = QInputDialog.getItem(s, "Import test case", "start.litematic of the test case:", cs, 0, False)
        if ok and n: s.imp(os.path.join(CASES, n, "start.litematic"))


class TriggerW(QWidget):
    changed = Signal()
    def __init__(s):
        super().__init__(); f = QFormLayout(s); f.setContentsMargins(0, 0, 0, 0); s.extra = {}; s.keep = None
        s.kind = QComboBox(); s.kind.addItems(problems.TRIGGERS); s.kind.setToolTip("\n".join(f"{k}: {v}" for k, v in problems.TRIGGERS.items()))
        s.block = QLineEdit(); pb = QPushButton("Pick..."); pb.clicked.connect(lambda: (lambda b: b and s.block.setText(b))(pick_block(s, s.block.text())))
        bw = QWidget(); bh = QHBoxLayout(bw); bh.setContentsMargins(0, 0, 0, 0); bh.addWidget(s.block, 1); bh.addWidget(pb)
        s.at = XYZ(); s.dur = QSpinBox(); s.dur.setRange(1, 1000); s.dur.setSuffix(" gt"); s.dur.setToolTip("pulse length (umtest pulse: exactly 1 gt)")
        s.desc = QLabel(); s.desc.setWordWrap(True)
        s.pist = QCheckBox("at = the piston chosen per state (geometry shapes: one update to one of the state's pistons)")
        for t, w in (("kind", s.kind), ("block", bw), ("", s.pist), ("at (rel. origin)", s.at), ("pulse length", s.dur), ("", s.desc)): f.addRow(t, w)
        for w in (s.kind.currentTextChanged, s.block.textChanged, s.at.changed, s.dur.valueChanged, s.pist.toggled): w.connect(lambda *_: (s.vis(), s.changed.emit()))
    def vis(s):
        k = s.kind.currentText(); s.block.setEnabled(k in ("pulse", "poke")); s.dur.setEnabled(k == "pulse"); s.desc.setText(problems.TRIGGERS.get(k, ""))
        s.pist.setEnabled(k == "update"); s.at.setEnabled(not (k == "update" and s.pist.isChecked()) and not s.keep)
    def get(s):
        d = dict(s.extra); k = s.kind.currentText(); d.update(kind=k, at=s.keep if s.keep and k == "fire" else "piston" if k == "update" and s.pist.isChecked() else s.at.get())
        if k in ("pulse", "poke"): d["block"] = s.block.text().strip()
        else: d.pop("block", None)
        if k == "pulse": d.update(placed_before_tick=1, removed_after_tick=s.dur.value())
        else: d.pop("placed_before_tick", None); d.pop("removed_after_tick", None)
        return d
    def set(s, v):
        v = v or {}; s.extra = dict(v)
        for w in (s.kind, s.block, s.dur, s.pist): w.blockSignals(True)
        at = v.get("at", [0, -1, 0]); s.pist.setChecked(at == "piston"); s.keep = at if at == "observer" else None   # observer = the observer that fires, chosen per state (kept as is)
        s.kind.setCurrentText(v.get("kind", "pulse")); s.block.setText(v.get("block", "redstone_block")); s.at.set(at if isinstance(at, list) else [0, 0, 0]); s.dur.setValue(int(v.get("removed_after_tick", 1)))
        for w in (s.kind, s.block, s.dur, s.pist): w.blockSignals(False)
        s.vis()


class WinW(QWidget):
    changed = Signal()
    def __init__(s):
        super().__init__(); f = QFormLayout(s); f.setContentsMargins(0, 0, 0, 0); s.extra = {}
        s.kind = QComboBox(); s.kind.addItems(problems.WINS); s.kind.setToolTip("\n".join(f"{k}: {v}" for k, v in problems.WINS.items()))
        s.tmax = QSpinBox(); s.tmax.setRange(1, 10 ** 7); s.tmax.setSuffix(" gt"); s.tmax.setToolTip("ticks before an attempt counts as undecided")
        s.ming = QSpinBox(); s.ming.setRange(0, 10 ** 7); s.ming.setToolTip("win kind dead: keep states dead after >= this many gt")
        s.hook = QLineEdit(); s.hook.setPlaceholderText("hooks.example:long_transient  (function(record) -> bool)"); s.desc = QLabel(); s.desc.setWordWrap(True)
        s.hook.setToolTip(problems.load_hook.__doc__ + "\n" + __import__("hooks").__doc__)
        s.tl = QSpinBox(); s.tl.setRange(0, 10 ** 6); s.tl.setToolTip("record 'trace': at most this many traces of winning states are stored per run (generic driver)")
        for t, w in (("kind", s.kind), ("tmax", s.tmax), ("min gt (dead)", s.ming), ("hook (custom)", s.hook), ("trace limit", s.tl), ("", s.desc)): f.addRow(t, w)
        for w in (s.kind.currentTextChanged, s.tmax.valueChanged, s.ming.valueChanged, s.hook.textChanged, s.tl.valueChanged): w.connect(lambda *_: (s.vis(), s.changed.emit()))
    def vis(s):
        k = s.kind.currentText(); s.ming.setEnabled(k == "dead"); s.hook.setEnabled(k == "custom"); s.desc.setText(problems.WINS.get(k, ""))
    def get(s):
        d = dict(s.extra); k = s.kind.currentText(); d.update(kind=k, tmax=s.tmax.value())
        if s.tl.value() != 100 or "trace_limit" in d: d["trace_limit"] = s.tl.value()
        if k == "dead": d["min_gt"] = s.ming.value()
        else: d.pop("min_gt", None)
        if k == "custom": d["hook"] = s.hook.text().strip()
        else: d.pop("hook", None)
        return d
    def set(s, v):
        v = v or {}; s.extra = dict(v)
        for w in (s.kind, s.tmax, s.ming, s.hook, s.tl): w.blockSignals(True)
        s.kind.setCurrentText(v.get("kind", "flying")); s.tmax.setValue(int(v.get("tmax", 400))); s.ming.setValue(int(v.get("min_gt", 0))); s.hook.setText(v.get("hook", "")); s.tl.setValue(int(v.get("trace_limit", 100)))
        for w in (s.kind, s.tmax, s.ming, s.hook, s.tl): w.blockSignals(False)
        s.vis()


class ModelW(QWidget):
    changed = Signal()
    def __init__(s):
        super().__init__(); f = QFormLayout(s); f.setContentsMargins(0, 0, 0, 0); s.extra = {}
        s.eng = QComboBox()
        for k, e in problems.ENGINES.items(): s.eng.addItem(f"{k} ({e['status']})", k); s.eng.setItemData(s.eng.count() - 1, e["text"], Qt.ToolTipRole)
        s.ver = QLineEdit(); s.ver.setPlaceholderText("engine / model version (e.g. git hash, MODEL_VERSION)"); s.desc = QLabel(); s.desc.setWordWrap(True)
        s.cmd = QLineEdit(); s.cmd.setPlaceholderText("worker argv (shell quoting); empty = the engine's default worker")
        s.cmd.setToolTip("protocol engines (generic driver): the program started as `<command> --config FILE`, speaking WORKER_PROTOCOL.md. Required for external / gpu")
        for t, w in (("engine", s.eng), ("version", s.ver), ("worker command", s.cmd), ("", s.desc)): f.addRow(t, w)
        s.eng.currentIndexChanged.connect(lambda *_: (s.vis(), s.changed.emit()))
        for w in (s.ver, s.cmd): w.textChanged.connect(lambda *_: s.changed.emit())
    def vis(s):
        e = problems.ENGINES.get(s.eng.currentData()); s.desc.setText((e["text"] + f"  [driver: {e.get('driver')}]") if e else ""); s.cmd.setEnabled(bool(e) and e.get("driver") == "bfdriver")
    def get(s):
        d = dict(s.extra); d.update(engine=s.eng.currentData(), version=s.ver.text().strip())
        if s.cmd.text().strip(): d["command"] = s.cmd.text().strip()
        else: d.pop("command", None)
        return d
    def set(s, v):
        v = v or {}; s.extra = dict(v)
        for w in (s.eng, s.ver, s.cmd): w.blockSignals(True)
        i = s.eng.findData(v.get("engine")); s.eng.setCurrentIndex(max(0, i)); s.ver.setText(str(v.get("version", "")))
        c = v.get("command", ""); s.cmd.setText(" ".join(c) if isinstance(c, list) else str(c))
        for w in (s.eng, s.ver, s.cmd): w.blockSignals(False)
        s.vis()


def wrap(w, get, set_, sig):
    w.get, w.set, w.changed_sig = get, set_, sig; return w


# ---------------------------------------------------------------- run / defaults page
class RunPage(QWidget):
    """one page for the defaults (all fields edited directly) and for runs (each field inherited or overridden)."""
    def __init__(s, tab, defaults):
        super().__init__(); s.tab, s.dmode, s.own, s.base, s.loading, s.fields = tab, defaults, {}, {}, False, {}
        outer = QVBoxLayout(s); outer.setContentsMargins(0, 0, 0, 0); sa = QScrollArea(); sa.setWidgetResizable(True); sa.setFrameShape(QFrame.NoFrame); outer.addWidget(sa)
        body = QWidget(); sa.setWidget(body); v = QVBoxLayout(body)
        s.title = QLabel(); s.title.setStyleSheet("font-weight: bold; font-size: 14px"); v.addWidget(s.title)
        s.summary = QLabel(); s.summary.setWordWrap(True); s.summary.setTextInteractionFlags(Qt.TextSelectableByMouse); v.addWidget(s.summary)
        s.summary.setToolTip(ui.gloss("raw space after new slots k run hash engine") + "\nestimate: raw space x measured CPU ms per raw index of a results-db run (pruning included), rough")
        if not defaults:
            g = QGroupBox("Identity and dependencies"); f = QFormLayout(g)
            s.id = QSpinBox(); s.id.setRange(1, 10 ** 6); s.id.editingFinished.connect(s.set_id)
            s.ext = QComboBox(); s.ext.activated.connect(s.set_ext); s.ext.setToolTip("inherit every field not overridden here from this run (else from Defaults)")
            s.dep = CheckList(); s.dep.changed.connect(s.set_dep); s.dep.setToolTip("must_extend: states made only of blocks of these runs are skipped (`new`)")
            for t, w in (("id", s.id), ("extends", s.ext), ("depends on", s.dep)): f.addRow(t, w)
            v.addWidget(g)
        s.alpha = CheckList(ordered=True); s.newl = CheckList(extra=(("auto", s.auto_new),)); s.newl.setToolTip("a state must contain one of these (skips states of the dependencies). auto = blocks absent from every dependency")
        s.aset = QComboBox()
        s.lmax = QSpinBox(); s.lmax.setRange(1, 64); s.lmax.setToolTip("column: max tower length (slots)")
        s.geo = GeometryW(); s.wld = WorldW(); s.bud = BudgetW(); s.org = XYZ(); s.plc = QComboBox(); s.plc.addItems(problems.PLACEMENTS); s.cst = ConstantW(); s.trg = TriggerW(); s.win = WinW()
        s.rec = CheckList(); s.rec.tips = problems.RECORDS; s.prn = CheckList(); s.pnote = QLineEdit(); s.mdl = ModelW()
        F = [("Block alphabet", [("alphabet_set", "alphabet set", wrap(s.aset, lambda: "" if s.aset.currentIndex() <= 0 else s.aset.currentText(), lambda x: s.aset.setCurrentIndex(max(0, s.aset.findText(x) if x else 0)), s.aset.currentTextChanged)),
                                 ("alphabet", "blocks (digit order)", wrap(s.alpha, s.alpha.get, lambda x: s.alpha.items(s.set_codes(), x or []), s.alpha.changed)),
                                 ("new", "new (must_extend)", wrap(s.newl, s.newl.get, lambda x: s.newl.items(s.eff("alphabet") or [], x or []), s.newl.changed)),
                                 ("budget", "budget (max blocks)", wrap(s.bud, s.bud.get, lambda x: s.bud.set_codes(s.eff("alphabet") or [], x or {}), s.bud.changed))]),
             ("Geometry (where blocks may be placed)", [("geometry", "slots / shapes", wrap(s.geo, s.geo.get, s.geo.set, s.geo.changed)),
                                                         ("world", "world box", wrap(s.wld, s.wld.get, s.wld.set, s.wld.changed)),
                                                         ("lmax", "lmax", wrap(s.lmax, s.lmax.value, lambda x: s.lmax.setValue(int(x or 1)), s.lmax.valueChanged)),
                                                         ("origin", "origin (world)", wrap(s.org, s.org.get, s.org.set, s.org.changed)),
                                                         ("placement", "placement", wrap(s.plc, s.plc.currentText, lambda x: s.plc.setCurrentText(x or "silent"), s.plc.currentTextChanged))]),
             ("Constant blocks (always present, the search expands on them)", [("constant", "", wrap(s.cst, s.cst.get, s.cst.set, s.cst.changed))]),
             ("Trigger (how the machine is started)", [("trigger", "", wrap(s.trg, s.trg.get, s.trg.set, s.trg.changed))]),
             ("Winning condition", [("win", "", wrap(s.win, s.win.get, s.win.set, s.win.changed))]),
             ("Records (statistics stored per state)", [("record", "", wrap(s.rec, s.rec.get, lambda x: s.rec.items(list(problems.RECORDS), x or []), s.rec.changed))]),
             ("Optimizations (pruning rules, see Prunes)", [("prune", "prunes", wrap(s.prn, s.prn.get, lambda x: s.prn.items(list(s.tab.raw.get("prunes", {})), x or []), s.prn.changed)),
                                                            ("prune_note", "note (this run only)", wrap(s.pnote, s.pnote.text, lambda x: s.pnote.setText(x or ""), s.pnote.textChanged))]),
             ("Simulator model", [("model", "", wrap(s.mdl, s.mdl.get, s.mdl.set, s.mdl.changed))])]
        for gt, fs in F:
            g = QGroupBox(gt); gl = QGridLayout(g)
            for i, (key, label, w) in enumerate(fs):
                cb = QCheckBox("in defaults" if defaults else "override")
                cb.setToolTip("checked: defined in [defaults] (runs inherit it); unchecked: not defined there, each run must set it (placeholder shown greyed)" if defaults else
                              "checked: this run sets the value; unchecked: inherited (shown greyed) from Defaults or the extended run")
                cb.toggled.connect(lambda on, k=key: s.override(k, on)); w.changed_sig.connect(lambda *_, k=key: s.edited(k))
                gl.addWidget(QLabel(label), i, 0); gl.addWidget(w, i, 1); gl.addWidget(cb, i, 2); s.fields[key] = (w, cb)
            gl.setColumnStretch(1, 1); v.addWidget(g)
        if not defaults:
            g = QGroupBox("Preview / sample simulation / tools (unsaved edits included)"); gv = QVBoxLayout(g); h = QHBoxLayout(); h2 = QHBoxLayout(); gv.addLayout(h); gv.addLayout(h2)
            s.idx = QSpinBox(); s.idx.setRange(0, 2 ** 31 - 1); s.idx.setToolTip("raw index of the state (see encoding)")
            s.codes_ed = QLineEdit(); s.codes_ed.setPlaceholderText("state as codes, first slot first: ou.pu.od"); s.codes_ed.returnPressed.connect(s.find_index)
            h.addWidget(QLabel("index")); h.addWidget(s.idx)
            for t, c, tip in (("random", lambda: s.idx.setValue(random.randrange(max(1, min(s.space(), 2 ** 31 - 1)))), "random index"),
                              ("Show state", s.show_state, "decode the index: codes and blocks (also fills the codes field)")):
                b = QPushButton(t); b.setToolTip(tip); b.clicked.connect(c); h.addWidget(b)
            h.addWidget(s.codes_ed, 1); b = QPushButton("-> index"); b.setToolTip("encode the codes into the raw index (inverse of Show state)"); b.clicked.connect(s.find_index); h.addWidget(b)
            for t, c, tip in (("View 3D", s.view3d, "constant + state (+ trigger block) in the 3D viewer"), ("View layout", s.view_layout, "constant blocks + every slot (glass) + trigger block: where the search places blocks"),
                              ("Simulate (umtest)", s.simulate, "one sample run with the engine: trace in the 3D viewer"), ("Add as test", s.as_test, "add this state as a test case <problem>_<run>_<index> (Tests tab)"),
                              ("Export run...", s.export_run, "write this run, resolved (no extends), with its alphabet and prunes as a standalone problem file (Import run reads it)"),
                              ("Launch run...", s.launch, "start the search of this run with its engine (BF manage)")):
                b = QPushButton(t); b.setToolTip(tip); b.clicked.connect(c); h2.addWidget(b)
            v.addWidget(g)
        v.addStretch()
        s.aset.currentTextChanged.connect(lambda *_: None if s.loading else s.refresh_lists())

    # ---- data
    def eff(s, k):
        return copy.deepcopy(s.own[k] if k in s.own else s.base.get(k, FIELD_DEFAULTS.get(k)))
    def set_codes(s): return list(s.tab.raw.get("alphabets", {}).get(s.eff("alphabet_set") or "", {}))
    def load(s, own, base, title):
        s.loading = True; s.own, s.base = own, base; s.title.setText(title)
        s.aset.blockSignals(True); s.aset.clear(); s.aset.addItem("(none)"); s.aset.addItems(list(s.tab.raw.get("alphabets", {}))); s.aset.blockSignals(False)
        s.prn.tips = {k: f"[{v.get('status', '?')}] {v.get('text', '')}" for k, v in s.tab.raw.get("prunes", {}).items()}
        if not s.dmode:
            s.id.setValue(int(own.get("id", 1)))
            others = [r["id"] for r in s.tab.raw.get("run", []) if r.get("id") != own.get("id")]
            s.ext.clear(); s.ext.addItem("(defaults)", None)
            for r in others: s.ext.addItem(f"run {r}", r)
            s.ext.setCurrentIndex(max(0, s.ext.findData(own.get("extends"))))
            s.dep.items([str(r) for r in others], [str(d) for d in own.get("depends", [])])
        for k, (w, cb) in s.fields.items():
            ov = k in s.own
            cb.blockSignals(True); cb.setChecked(ov); cb.blockSignals(False); w.set(s.eff(k)); w.setEnabled(ov)
        s.loading = False; s.update_summary()
    def refresh_lists(s):
        s.loading = True
        for k in ("alphabet", "new", "budget"): w, _ = s.fields[k]; w.set(s.eff(k))
        s.loading = False
    def override(s, k, on):
        if s.loading: return
        w, _ = s.fields[k]
        if on: s.own[k] = w.get()
        else: s.own.pop(k, None); s.loading = True; w.set(s.eff(k)); s.loading = False
        w.setEnabled(on); s.after(k)
    def edited(s, k):
        if s.loading: return
        w, cb = s.fields[k]
        if cb.isChecked(): s.own[k] = w.get(); s.after(k)
    def after(s, k):
        if k in ("alphabet_set", "alphabet"): s.refresh_lists()
        s.tab.changed(); s.update_summary()
    def set_id(s):
        if s.loading or s.id.value() == s.own.get("id"): return
        new = s.id.value()
        if new in [r["id"] for r in s.tab.raw["run"]]: QMessageBox.warning(s, "Run id", f"id {new} exists"); s.id.setValue(s.own["id"]); return
        old = s.own["id"]; s.own["id"] = new; s.tab.items[new] = s.tab.items.pop(old)
        for r in s.tab.raw["run"]:   # keep references valid
            if r.get("extends") == old: r["extends"] = new
            if old in r.get("depends", []): r["depends"] = [new if d == old else d for d in r["depends"]]
        s.tab.changed(rebuild=True, keep=new)
    def set_ext(s, *_):
        if s.loading: return
        e = s.ext.currentData()
        if e is None: s.own.pop("extends", None)
        else: s.own["extends"] = e
        s.tab.changed(rebuild=True, keep=s.own.get("id"))
    def set_dep(s):
        if s.loading: return
        s.own["depends"] = [int(x) for x in s.dep.get()]; s.tab.changed(); s.update_summary()
    def auto_new(s):
        try: p = s.tab.problem(); a = problems.auto_new(p, s.own["id"])
        except Exception as e: return QMessageBox.warning(s, "auto new", str(e))
        w, cb = s.fields["new"]; cb.setChecked(True); w.set(a); s.own["new"] = a; s.after("new")

    # ---- summary / preview
    def resolved(s):
        p = s.tab.problem(); return p, p.runs[s.own["id"]]
    def space(s):
        try: return problems.raw_space(s.resolved()[1])
        except Exception: return 1
    def update_summary(s):
        if s.dmode: s.summary.setText("Values every run inherits unless it (or the run it extends) overrides them. Unchecked = not defined in [defaults]: every run must set it."); return
        try:
            p, c = s.resolved(); eng = c.get("model", {}).get("engine"); why = problems.ENGINES[eng]["check"](c) if eng in problems.ENGINES else ["unknown engine"]
            src = f"run {s.own['extends']}" if "extends" in s.own else "Defaults"
            rows = s.tab.dbrows; est = problems.cost_estimate(c, rows); r = rows.get(s.own["id"]); old = s.tab.saved_hash(s.own["id"]); h = problems.run_hash(c)
            lines = [f"inherits from {src}  |  raw space {problems.raw_space(c):,} states, after new {problems.filtered_space(c):,}, {problems.n_slots(c)} slots, k={len(c['alphabet'])}  |  run hash {h}",
                     f"engine {eng}: " + ("can run it" if not why else "; ".join(why)),
                     ("estimate: ~%.3g CPU h (~%.3g h on 10 workers), from the measured cost of run %s" % (est[0], est[0] / 10, est[1])) if est else "estimate: no measured run in the results db yet",
                     (f"results db: {r['pct']:.1f}% done of {r['total']:,}, {r['flying']} flying" + ("" if r["total"] == problems.raw_space(c) else f"  <b>(db raw total differs: {r['total']:,})</b>")) if r else "results db: no results for this run"]
            if r and old and old != h: lines.append(f"<b style='color:#c00'>definition changed since the last save (hash {old} -> {h}): the stored results belong to the old definition</b>")
            s.summary.setText("<br>".join(lines))
            s.idx.setMaximum(max(0, min(problems.raw_space(c) - 1, 2 ** 31 - 1)))
        except Exception as e: s.summary.setText(f"cannot resolve: {e}")
    def state(s):
        p, c = s.resolved(); i = s.idx.value(); return p, p.state_cfg(s.own["id"], i), i, p.decode(s.own["id"], i), p.state(s.own["id"], i)
    def show_state(s):
        try: p, c, i, codes, st = s.state()
        except Exception as e: return QMessageBox.warning(s, "State", str(e))
        s.codes_ed.setText(".".join(codes))
        QMessageBox.information(s, f"Run {s.own['id']} index {i}", f"codes (first slot first): {'.'.join(codes)}\n\n" + "\n".join(problems.bstr(b) for b in st) + f"\n\ntrigger: {problems.trigger_line(c) if c.get('trigger') else '-'} (world coords)")
    def view3d(s):
        try:
            p, c, i, codes, st = s.state(); t = c.get("trigger") or {}
            bl = list(st) + ([(*t["at"], *problems.parse_block(t["block"]))] if t.get("kind") in ("pulse", "poke") and t.get("block") else [])
            m = [min(b[j] for b in bl) for j in range(3)]; d = tempfile.mkdtemp(prefix="bf_preview_"); f = os.path.join(d, f"run{s.own['id']}_{i}.litematic")
            litematic.write(f, [(b[0] - m[0], b[1] - m[1], b[2] - m[2], b[3], b[4]) for b in bl if b[3] != "air"]); s.tab.open_view(f)
        except Exception as e: QMessageBox.warning(s, "View 3D", str(e))
    def find_index(s):
        try: p, c = s.resolved(); i = p.encode(s.own["id"], [x for x in s.codes_ed.text().strip().replace(",", ".").split(".") if x])
        except Exception as e: return QMessageBox.warning(s, "Index", str(e))
        if i > s.idx.maximum(): return QMessageBox.information(s, "Index", f"index {i:,} (above the spin box range)")
        s.idx.setValue(i); s.tab.log(f"BF problems: run {s.own['id']} {s.codes_ed.text()} = index {i:,}")
    def view_layout(s):
        try:
            p, c = s.resolved(); n = problems.n_slots(c)
            if n > 4096: return QMessageBox.information(s, "Layout", f"{n} slots: too many to show")
            bl = [(*b["at"], *problems.parse_block(b["block"])) for b in c.get("constant", [])] + [(*x, "glass", {}) for x in problems.slots_of(c, n)]
            t = c.get("trigger", {})
            if t.get("kind") in ("pulse", "poke") and t.get("block"): bl.append((*t["at"], *problems.parse_block(t["block"])))
            bl = [b for b in bl if b[3] != "air"]; m = [min(b[j] for b in bl) for j in range(3)]
            f = os.path.join(tempfile.mkdtemp(prefix="bf_layout_"), f"run{s.own['id']}_layout.litematic")
            litematic.write(f, [(b[0] - m[0], b[1] - m[1], b[2] - m[2], b[3], b[4]) for b in bl]); s.tab.open_view(f)
            s.tab.log(f"BF problems: layout of run {s.own['id']}: glass = the {n} slots, plus constant and trigger blocks")
        except Exception as e: QMessageBox.warning(s, "Layout", str(e))
    def as_test(s):
        if not s.tab.add_test: return
        try: p, c, i, codes, st = s.state(); trig = problems.scenario_trigger(c)
        except Exception as e: return QMessageBox.warning(s, "Add as test", str(e))
        name = f"{os.path.basename(os.path.dirname(s.tab.path))}_{s.own['id']}_{i}"
        ok = s.tab.add_test(name, st, c["origin"], min(int(c.get("win", {}).get("tmax", 100)), 300), f"brute force {p.name} run {s.own['id']}, index {i}, state {'.'.join(codes)} (from BF problems)", trig)
        QMessageBox.information(s, "Add as test", f"test {name} " + ("added (Tests tab)" if ok else "already exists"))
    def export_run(s):
        try: p, c = s.resolved()
        except Exception as e: return QMessageBox.warning(s, "Export run", str(e))
        f = QFileDialog.getSaveFileName(s, "Export run (standalone problem file)", os.path.join(os.path.dirname(s.tab.path), f"run{s.own['id']}_export.toml"), "TOML (*.toml)")[0]
        if not f: return
        problems.save(f, export_run(p, s.own["id"]), f"# Run {s.own['id']} of problem {p.name}, resolved (exported by BF problems). Import run reads it.")
        s.tab.log(f"BF problems: exported run {s.own['id']} to {f}")
    def simulate(s):
        if getattr(s, "rep", None) and s.rep.isRunning(): return
        if not UMTEST.exists(): return QMessageBox.information(s, "Simulate", "umtest binary missing (cd ai/lean && lake build umtest)")
        try: p, c, i, codes, st = s.state(); blocks, trig = problems.world(c, st)
        except Exception as e: return QMessageBox.warning(s, "Simulate", str(e))
        t = min(int(c.get("win", {}).get("tmax", 100)), 300); s.tab.log(f"BF problems: simulating run {s.own['id']} index {i} ({'.'.join(codes)}) for {t} gt")
        s.rep = Replay(blocks, trig, t); s.rep.done.connect(lambda tr, err: s.tab.open_view(tr) if tr else QMessageBox.warning(s, "Simulate", err)); s.rep.start()
    def launch(s):
        try: p, c = s.resolved()
        except Exception as e: return QMessageBox.warning(s, "Launch", str(e))
        eng = c.get("model", {}).get("engine"); why = problems.ENGINES[eng]["check"](c) if eng in problems.ENGINES else ["unknown engine"]
        if why: return QMessageBox.information(s, "Launch", f"engine {eng} cannot run this run:\n- " + "\n- ".join(why))
        if s.tab.dirty: return QMessageBox.information(s, "Launch", "save the problem first (the search reads the saved file)")
        s.tab.launch(s.tab.path, s.own["id"])


# ---------------------------------------------------------------- other pages
class TablePage(QWidget):
    """generic editable table page: rows of strings; commit(rows) writes back."""
    def __init__(s, title, cols, help_=""):
        super().__init__(); v = QVBoxLayout(s); t = QLabel(title); t.setStyleSheet("font-weight: bold; font-size: 14px"); v.addWidget(t)
        if help_: h = QLabel(help_); h.setWordWrap(True); v.addWidget(h)
        s.tb = QTableWidget(0, len(cols)); s.tb.setHorizontalHeaderLabels(cols); s.tb.horizontalHeader().setStretchLastSection(True); s.tb.itemChanged.connect(lambda _: s.commit()); v.addWidget(s.tb, 1)
        s.bar = QHBoxLayout()
        for t, c in (("Add", s.add), ("Remove", s.remove), ("up", lambda: s.move(-1)), ("down", lambda: s.move(1))): b = QPushButton(t); b.clicked.connect(c); s.bar.addWidget(b)
        s.bar.addStretch(); v.addLayout(s.bar); s.on_commit = lambda rows: None
    def fill(s, rows):
        s.tb.blockSignals(True); s.tb.setRowCount(0)
        for r in rows:
            i = s.tb.rowCount(); s.tb.insertRow(i)
            for j, x in enumerate(r): s.tb.setItem(i, j, QTableWidgetItem("" if x is None else str(x)))
        s.tb.blockSignals(False); s.tb.resizeColumnsToContents(); s.decorate()
    def rows(s): return [[(s.tb.item(i, j).text() if s.tb.item(i, j) else "") for j in range(s.tb.columnCount())] for i in range(s.tb.rowCount())]
    def commit(s): s.on_commit(s.rows()); s.decorate()
    def decorate(s): pass
    def add(s): s.tb.insertRow(s.tb.rowCount()); s.commit()
    def remove(s):
        for r in sorted({i.row() for i in s.tb.selectedIndexes()}, reverse=True): s.tb.removeRow(r)
        s.commit()
    def move(s, d):
        i = s.tb.currentRow(); j = i + d
        if i < 0 or not 0 <= j < s.tb.rowCount(): return
        a, b = s.rows()[i], s.rows()[j]; rs = s.rows(); rs[i], rs[j] = b, a; s.fill(rs); s.tb.setCurrentCell(j, 0); s.commit()


def export_run(p, run):
    """standalone problem dict holding run `run` of Problem p resolved (no extends/depends), its alphabet set and prunes."""
    c = p.runs[run]; r = {k: copy.deepcopy(v) for k, v in c.items() if k not in ("blocks",)}; r["depends"] = []; r["exported_from"] = f"{p.name} run {run}"
    return {"problem": {"name": f"{p.name}-run{run}", "title": f"run {run} of {p.info.get('title', p.name)}", "format": "um-bf-problem/1"},
            "results": {"codes": dict(p.codes)}, "alphabets": {c["alphabet_set"]: dict(p.raw["alphabets"][c["alphabet_set"]])},
            "prunes": {k: dict(p.raw["prunes"][k]) for k in c.get("prune", []) if k in p.raw.get("prunes", {})}, "run": [r]}


def num(t):
    try: return int(t)
    except ValueError:
        try: return float(t)
        except ValueError: return t


class ProblemTab(QWidget):
    """open_view(path), log(msg), launch(problem_path, run_id) come from the main window."""
    def __init__(s, open_view, log=lambda m: None, launch=lambda p, r: None, add_test=None):
        super().__init__(); s.open_view, s.log, s.launch, s.add_test = open_view, log, launch, add_test
        s.dbrows = {}; s.hist = []; s.hpos = -1
        s.path = None; s.raw = {}; s.saved = {}; s.dirty = False; s._prob = None; s.cur_set = None; s.items = {}
        h = QHBoxLayout(s); h.setContentsMargins(2, 2, 2, 2); sp = QSplitter(Qt.Horizontal); h.addWidget(sp)
        # left: problems, navigation, run buttons, save
        L = QWidget(); lv = QVBoxLayout(L); lv.setContentsMargins(0, 0, 0, 0)
        s.on_dirty = lambda dirty: None   # set by the main window (tab title marker)
        s.cfg = QSettings("UltimateModel", "testbench")
        s.pc = QComboBox(); s.pc.activated.connect(lambda _: s.open(s.pc.currentData())); lv.addWidget(s.pc)
        s.btn = {}
        def row(spec):
            r = QHBoxLayout()
            for t, c, tip in spec: b = QPushButton(t); b.setToolTip(tip); b.clicked.connect(c); r.addWidget(b); s.btn[t] = b
            lv.addLayout(r)
        row((("New...", s.new_problem, "new problem from the template"), ("Copy...", s.copy_problem, "new problem with this one's config (own results db)"),
             ("Delete...", s.delete_problem, "move the problem folder to problem/.trash/"), ("Folder", s.folder, "open the problem folder")))
        row((("Rescan", s.rescan, "re-read the problem folder list (problems added outside the GUI)"), ("Restore deleted...", s.restore_trash, "move a problem back from problem/.trash/"),
             ("Load .bak", s.load_bak, "load the version before the last save (problem.toml.bak) as unsaved edits")))
        s.filt = QLineEdit(); s.filt.setPlaceholderText("filter runs (Ctrl+F)"); s.filt.setClearButtonEnabled(True); s.filt.textChanged.connect(lambda _: s.apply_filter()); lv.addWidget(s.filt)
        s.nav = QTreeWidget(); s.nav.setHeaderHidden(True); s.nav.currentItemChanged.connect(s.nav_go); lv.addWidget(s.nav, 1)
        row((("Add run", s.add_run, "new run extending the last one"), ("Copy run", s.copy_run, "Ctrl+D (in the tree)"), ("Remove run", s.remove_run, "Delete (in the tree)"),
             ("up", lambda: s.move_run(-1), "Alt+Up (in the tree)"), ("down", lambda: s.move_run(1), "Alt+Down (in the tree)")))
        row((("Import run...", s.import_run, "copy a run (resolved) from another problem file or an exported run"), ("Changes...", s.show_changes, "diff of the unsaved edits vs the file"),
             ("Undo", s.undo, "Ctrl+Z (outside text fields)"), ("Redo", s.redo, "Ctrl+Shift+Z")))
        r = QHBoxLayout(); s.sv = QPushButton("Save"); s.sv.setToolTip("Ctrl+S"); s.sv.clicked.connect(s.save); s.rv = QPushButton("Revert"); s.rv.clicked.connect(s.revert); s.st = QLabel()
        s.st.setToolTip("unsaved edits are autosaved every few seconds to .problem.toml.autosave next to the file; opening the problem after a crash offers to restore them")
        for w in (s.sv, s.rv, s.st): r.addWidget(w)
        lv.addLayout(r); sp.addWidget(L); s.sp_main = sp
        # right: pages + validation
        R = QSplitter(Qt.Vertical); s.stack = QStackedWidget(); R.addWidget(s.stack)
        s.val = QTreeWidget(); s.val.setHeaderLabels(["level", "where", "message"]); s.val.setRootIsDecorated(False); s.val.itemDoubleClicked.connect(s.val_go); s.vs = []
        s.val.header().setSectionResizeMode(2, QHeaderView.Stretch)
        vw = QWidget(); vl = QVBoxLayout(vw); vl.setContentsMargins(0, 0, 0, 0); vr = QHBoxLayout(); vr.addWidget(QLabel("Validation (double-click: go to it):")); s.vshow = {}
        for l in ("error", "warning", "info"):
            cb = QCheckBox(l + "s"); cb.setChecked(True); cb.toggled.connect(lambda _: s.fill_val()); vr.addWidget(cb); s.vshow[l] = cb
        vr.addStretch(); vl.addLayout(vr); vl.addWidget(s.val, 1)
        R.addWidget(vw); R.setSizes([560, 150]); sp.addWidget(R); sp.setSizes([270, 900]); s.sp_right = R
        for k, w in (("main", sp), ("right", R)):
            v = s.cfg.value(f"bfproblems/split_{k}")
            if v: w.setSizes([int(x) for x in v])
            w.splitterMoved.connect(lambda *_, k=k, w=w: s.cfg.setValue(f"bfproblems/split_{k}", w.sizes()))
        s.pages = {}
        s.pp = QWidget(); f = QFormLayout(s.pp); s.pf = {}
        for k, lab in (("name", "name"), ("title", "title"), ("description", "description"), ("format", "format")):
            w = QPlainTextEdit() if k == "description" else QLineEdit()
            if k == "description": w.setMaximumHeight(90); w.textChanged.connect(lambda k=k: s.set_problem(k))
            else: w.textEdited.connect(lambda _=0, k=k: s.set_problem(k))
            if k == "format": w.setReadOnly(True)
            f.addRow(lab, w); s.pf[k] = w
        s.db = QLineEdit(); s.db.textEdited.connect(lambda _: s.set_results()); b = QPushButton("Browse..."); b.clicked.connect(s.pick_db)
        dw = QWidget(); dh = QHBoxLayout(dw); dh.setContentsMargins(0, 0, 0, 0); dh.addWidget(s.db, 1); dh.addWidget(b); f.addRow("results db (rel. to the file)", dw)
        s.codes = TablePage("Outcome codes", ["name", "value"], "byte stored per raw index (table chunks) / code of table special; names used by the tabs: dead_long, flying, loop_in_place, undecided, out_of_scope, pruned")
        s.codes.on_commit = lambda rows: s.set_results(); f.addRow(s.codes)
        s.pages["problem"] = s.add_page(s.pp)
        s.defp = RunPage(s, True); s.pages["defaults"] = s.add_page(s.defp)
        s.alp = QWidget(); al = QHBoxLayout(s.alp); s.sets = QListWidget(); s.sets.currentTextChanged.connect(s.show_set)
        lc = QVBoxLayout(); lc.addWidget(QLabel("<b>Alphabet sets</b>")); lc.addWidget(s.sets, 1)
        for t, c in (("Add set", s.add_set), ("Rename", s.rename_set), ("Remove", s.remove_set)): b = QPushButton(t); b.clicked.connect(c); lc.addWidget(b)
        al.addLayout(lc)
        s.codesw = TablePage("Codes of the set", ["code", "block state"], "code -> block state of the model (double-click the state: picker). A run picks codes from one set; their order there is the digit order.")
        s.codesw.on_commit = s.set_codes; s.codesw.tb.cellDoubleClicked.connect(lambda r, c: s.pick_code(r) if c == 1 else None)
        s.codesw.decorate = lambda: s.mark_blocks(s.codesw.tb, 1); al.addWidget(s.codesw, 1); s.pages["alphabets"] = s.add_page(s.alp)
        s.prp = TablePage("Prunes (optimizations)", ["name", "status P/H", "text"], "pruning rules a run can enable. P = proved in Lean, H = hypothesis (results then hold only under it). Implemented by name in umbrute (Lean) and in prunes.py (generic driver): opt1, opt2, s1_requeue.")
        s.prp.on_commit = s.set_prunes; s.pages["prunes"] = s.add_page(s.prp)
        s.lp = QWidget(); lf = QFormLayout(s.lp); s.lf = {}
        for k, lab in (("script", "script (rel. to the file)"), ("db_flag", "db flag"), ("status", "status args (space separated)"), ("progress", "progress regex"), ("prompt", "prompt regex"),
                       ("default_mem_gb", "default memory cap GB"), ("default_nice", "default nice")):
            w = QLineEdit(); w.textEdited.connect(lambda _=0: s.set_launcher()); lf.addRow(lab, w); s.lf[k] = w
        s.opt = TablePage("Script options (form of BF manage)", ["flag", "type", "default", "min", "max", "omit", "help", "run field"], "type: int / float / bool / str; default 'cpus-2' = cores - 2; omit = value meaning 'do not pass'; run field = dotted path in the launched run's config (win.tmax, origin.1): BF manage fills the option from it")
        s.opt.on_commit = lambda rows: s.set_launcher(); lf.addRow(s.opt); s.pages["launcher"] = s.add_page(s.lp)
        s.runp = RunPage(s, False); s.pages["run"] = s.add_page(s.runp)
        s.ov = QTableWidget(0, 13); s.ov.setHorizontalHeaderLabels(["run", "extends", "depends", "alphabet", "new", "slots", "raw space", "after new", "engine", "done %", "flying", "hash", "edited"])
        s.ov.setEditTriggers(QAbstractItemView.NoEditTriggers); s.ov.setSelectionBehavior(QAbstractItemView.SelectRows); s.ov.cellDoubleClicked.connect(lambda r, _c: s.nav.setCurrentItem(s.items.get(s.ov.item(r, 0).data(Qt.UserRole))))
        ow = QWidget(); ol = QVBoxLayout(ow); t = QLabel("Runs overview (double-click: open the run)"); t.setStyleSheet("font-weight: bold; font-size: 14px"); ol.addWidget(t); ol.addWidget(s.ov, 1)
        b = QPushButton("Reload results db"); b.clicked.connect(lambda: (s.load_db(), s.fill_overview())); ol.addWidget(b); s.pages["runs"] = s.add_page(ow)
        for k, c in ((QKeySequence.Save, s.save), (QKeySequence.Undo, s.undo), (QKeySequence.Redo, s.redo), (QKeySequence("F5"), s.reload_db),
                     (QKeySequence.Find, lambda: (s.filt.setFocus(), s.filt.selectAll()))): QShortcut(k, s, activated=c, context=Qt.WidgetWithChildrenShortcut)
        for k, c in ((QKeySequence.Delete, s.remove_run), (QKeySequence("Ctrl+D"), s.copy_run), (QKeySequence("Alt+Up"), lambda: s.move_run(-1)), (QKeySequence("Alt+Down"), lambda: s.move_run(1))):
            QShortcut(k, s.nav, activated=c, context=Qt.WidgetShortcut)
        s.vt = QTimer(s); s.vt.setSingleShot(True); s.vt.timeout.connect(s.validate)
        s.at = QTimer(s); s.at.setSingleShot(True); s.at.timeout.connect(s.autosave); s.autosaved = None
        s.fill_problems(); last = s.cfg.value("bfproblems/last")
        if s.pc.count(): s.open(last if s.pc.findData(last) >= 0 else s.pc.itemData(0))
        s.buttons()
        ui.apply_tips(s)

    def add_page(s, w):
        sa = QScrollArea(); sa.setWidgetResizable(True); sa.setFrameShape(QFrame.NoFrame); sa.setWidget(w); s.stack.addWidget(sa); return sa

    # ---- file
    def problem(s):
        if s._prob is None: s._prob = problems.Problem(s.path, s.raw)
        return s._prob
    def ask_discard(s):
        if not s.dirty: return True
        if QMessageBox.question(s, "BF problems", "Discard the unsaved changes?") != QMessageBox.Yes: return False
        s.drop_autosave(); return True
    def ask_close(s):
        """main window closing: Save / Discard / Cancel. True = may close."""
        if not s.dirty: return True
        b = QMessageBox.question(s, "BF problems", f"Unsaved changes in {s.path}.\nSave them? (Discard keeps nothing; Cancel stays open)",
                                 QMessageBox.Save | QMessageBox.Discard | QMessageBox.Cancel)
        if b == QMessageBox.Save: s.save(); return not s.dirty
        if b == QMessageBox.Discard: s.drop_autosave(); s.dirty = False; return True
        return False
    def autosave_path(s, path=None):
        p = path or s.path; return os.path.join(os.path.dirname(p), "." + os.path.basename(p) + ".autosave") if p else None
    def autosave(s):
        """crash safety: the unsaved config goes to .problem.toml.autosave (written atomically), removed on save / revert / discard."""
        if not s.path or not s.dirty: return
        f = s.autosave_path()
        try:
            txt = f"# AUTOSAVE of {os.path.basename(s.path)} ({time.strftime('%Y-%m-%d %H:%M:%S')}): unsaved GUI edits, offered for restore when the problem is opened\n" + problems.dumps(s.raw)
            with open(f + ".tmp", "w") as fh: fh.write(txt)
            os.replace(f + ".tmp", f); s.autosaved = time.strftime("%H:%M:%S"); s.status(schedule=False)
        except Exception as e: s.log(f"BF problems: autosave failed: {e}")
    def drop_autosave(s, path=None):
        f = s.autosave_path(path); s.autosaved = None
        if f and os.path.exists(f):
            try: os.remove(f)
            except OSError: pass
    def open(s, path):
        if path == s.path or not path: return
        if not s.ask_discard(): s.pc.setCurrentIndex(s.pc.findData(s.path)); return
        try: raw = problems.tomllib.load(open(path, "rb"))
        except Exception as e: return QMessageBox.critical(s, "Open", f"{path}: {e}")
        raw.setdefault("run", []); edits = None; af = s.autosave_path(path)
        if os.path.exists(af):
            try:
                a = problems.tomllib.load(open(af, "rb")); a.setdefault("run", [])
                if a != raw:
                    n = sum(1 for l in difflib.unified_diff(problems.dumps(raw).splitlines(), problems.dumps(a).splitlines(), lineterm="") if l[:1] in "+-" and l[:3] not in ("+++", "---"))
                    b = QMessageBox.question(s, "Restore autosave", f"{os.path.relpath(path, problems.PROBLEMS)} has unsaved edits from {time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(os.path.getmtime(af)))} "
                                             f"(GUI closed without saving, or a crash; {n} changed lines).\n\nYes: restore them (as unsaved edits)\nNo: delete the autosave\nCancel: open the saved file, keep the autosave",
                                             QMessageBox.Yes | QMessageBox.No | QMessageBox.Cancel)
                    if b == QMessageBox.Yes: edits = a
                    elif b == QMessageBox.No: s.drop_autosave(path)
                else: s.drop_autosave(path)
            except Exception as e: s.log(f"BF problems: autosave {af} unreadable ({e}), ignored")
        s.path, s.raw, s.saved = path, raw, copy.deepcopy(raw); s.dirty = False; s._prob = None; s.autosaved = None
        s.hist, s.hpos = [copy.deepcopy(raw)], 0
        if edits is not None: s.raw = edits; s.hist.append(copy.deepcopy(edits)); s.hpos = 1; s.dirty = True; s.autosaved = "restored"; s.log(f"BF problems: restored the autosaved edits of {path}")
        i = s.pc.findData(path)
        if i >= 0: s.pc.setCurrentIndex(i)
        s.cfg.setValue("bfproblems/last", path); s.load_db(); s.rebuild(); s.validate(); s.status()
    def revert(s):
        if s.path and s.ask_discard(): p = s.path; s.path = None; s.dirty = False; s.open(p)
    def fill_problems(s):
        s.pc.clear()
        for f_ in problems.problem_files(): s.pc.addItem(os.path.relpath(os.path.dirname(f_), problems.PROBLEMS), f_)
        if s.path and s.pc.findData(s.path) >= 0: s.pc.setCurrentIndex(s.pc.findData(s.path))
    def rescan(s):
        s.fill_problems(); s.log(f"BF problems: {s.pc.count()} problem(s) found")
        if not s.path and s.pc.count(): s.open(s.pc.itemData(0))
    def restore_trash(s):
        t = os.path.join(problems.PROBLEMS, ".trash"); ds = sorted(os.listdir(t), reverse=True) if os.path.isdir(t) else []
        if not ds: return QMessageBox.information(s, "Restore deleted", "problem/.trash/ is empty")
        d, ok = QInputDialog.getItem(s, "Restore deleted", "deleted problem (name_date_time):", ds, 0, False)
        if not ok: return
        n = d.rsplit("_", 2)[0] if d.count("_") >= 2 else d; dst = os.path.join(problems.PROBLEMS, n); k = 2
        while os.path.exists(dst): dst = os.path.join(problems.PROBLEMS, f"{n}_restored{k}"); k += 1
        shutil.move(os.path.join(t, d), dst); s.log(f"BF problems: restored {d} as {os.path.basename(dst)}"); s.fill_problems()
        if os.path.exists(os.path.join(dst, "problem.toml")): s.open(os.path.join(dst, "problem.toml"))
    def load_bak(s):
        if not s.path: return
        b = s.path + ".bak"
        if not os.path.exists(b): return QMessageBox.information(s, "Load .bak", "no problem.toml.bak (written by the first GUI save)")
        try: raw = problems.tomllib.load(open(b, "rb"))
        except Exception as e: return QMessageBox.critical(s, "Load .bak", str(e))
        raw.setdefault("run", []); s.raw = raw; s.changed(rebuild=True); s.log("BF problems: loaded problem.toml.bak as unsaved edits (Save to keep it, Undo to go back)")
    def reload_db(s):
        s.load_db(); s.label_runs(); s.validate()
        it = s.nav.currentItem()
        if it and it.data(0, Qt.UserRole) == "runs": s.fill_overview()
        s.log("BF problems: results db reloaded")
    def save(s):
        if not s.path: return
        errs = [v for v in problems.validate(s.raw, os.path.dirname(s.path)) if v[0] == "error"]
        if errs and QMessageBox.question(s, "Save", f"{len(errs)} validation error(s). Save anyway?") != QMessageBox.Yes: return
        txt = open(s.path).read() if os.path.exists(s.path) else ""
        if any(l.strip().startswith("#") for l in txt.splitlines()) and not txt.startswith(HEADER.splitlines()[0]):
            if QMessageBox.question(s, "Save", "This file has hand-written comments; the GUI writes plain TOML (comments lost, the old file is kept as problem.toml.bak). Save?") != QMessageBox.Yes: return
        try: problems.save(s.path, s.raw, HEADER)
        except Exception as e: return QMessageBox.critical(s, "Save", str(e))
        s.saved = copy.deepcopy(s.raw); s.dirty = False; s.drop_autosave(); s.status(); s.log(f"BF problems: saved {s.path}")
    def changed(s, rebuild=False, keep=None):
        s._prob = None; s.dirty = s.raw != s.saved; s.status(); s.vt.start(400)
        if s.raw != s.hist[s.hpos]: s.hist = s.hist[:s.hpos + 1][-200:] + [copy.deepcopy(s.raw)]; s.hpos = len(s.hist) - 1   # undo snapshots
        if rebuild: s.rebuild(keep)
        else: s.label_runs()
    def restore(s, i):
        cur = s.nav.currentItem().data(0, Qt.UserRole) if s.nav.currentItem() else None
        s.hpos = i; s.raw = copy.deepcopy(s.hist[i]); s._prob = None; s.dirty = s.raw != s.saved; s.rebuild(cur); s.status(); s.vt.start(100)
    def undo(s):
        if s.hpos > 0: s.restore(s.hpos - 1)
    def redo(s):
        if s.hpos < len(s.hist) - 1: s.restore(s.hpos + 1)
    def show_changes(s):
        a = problems.dumps(s.saved).splitlines(); b = problems.dumps(s.raw).splitlines()
        d = "\n".join(difflib.unified_diff(a, b, "saved", "edited", lineterm="")) or "(no changes)"
        dl = QDialog(s); dl.setWindowTitle("Unsaved changes"); dl.resize(800, 500); v = QVBoxLayout(dl); t = QPlainTextEdit(d); t.setReadOnly(True)
        t.setFont(QFontDatabase.systemFont(QFontDatabase.FixedFont)); v.addWidget(t); dl.exec()
    def saved_hash(s, run):
        try:
            if getattr(s, "_sp", (None,))[0] is not s.saved: s._sp = (s.saved, problems.Problem(s.path, s.saved))
            return problems.run_hash(s._sp[1].runs[run])
        except Exception: return None
    def load_db(s):
        """results db of the problem (read-only) -> s.dbrows {run: breakdown row}; empty if none."""
        s.dbrows = {}
        try:
            db = problems.Problem(s.path, s.raw).db
            if db and os.path.exists(db):
                s.dbrows = {x["run"]: x for x in problems.breakdown_of(db, s.raw.get("results", {}).get("codes", CODES))}
        except Exception as e: s.log(f"BF problems: results db not read: {e}")
    def import_run(s):
        if not s.raw: return
        f = QFileDialog.getOpenFileName(s, "Import run from a problem file", problems.PROBLEMS, "Problem (*.toml)")[0]
        if not f: return
        try: src = problems.load(f)
        except Exception as e: return QMessageBox.critical(s, "Import run", str(e))
        if not src.runs: return QMessageBox.information(s, "Import run", "no runs in that file")
        ids = [str(r) for r in src.runs]; r, ok = QInputDialog.getItem(s, "Import run", f"run of {src.name}:", ids, 0, False)
        if not ok: return
        c = src.runs[int(r)]; al = s.raw.setdefault("alphabets", {}); name = c["alphabet_set"]; sset = src.raw["alphabets"][name]
        if name in al and any(al[name].get(k) != v for k, v in sset.items() if k in c["alphabet"]):
            base = name; n = 2
            while name in al: name = f"{base}_{n}"; n += 1
        al.setdefault(name, {}).update({k: v for k, v in sset.items() if k not in al.get(name, {})})
        pr = s.raw.setdefault("prunes", {})
        for k in c.get("prune", []):
            if k not in pr and k in src.raw.get("prunes", {}): pr[k] = dict(src.raw["prunes"][k])
        nid = max([x["id"] for x in s.raw["run"]], default=0) + 1
        run = {k: copy.deepcopy(v) for k, v in c.items() if k != "blocks"}; run.update(id=nid, alphabet_set=name, depends=[], imported_from=f"{os.path.relpath(f, problems.ROOT)} run {r}")
        s.raw["run"].append(run); s.changed(rebuild=True, keep=nid); s.log(f"BF problems: imported run {r} of {src.name} as run {nid} (alphabet set {name}; depends cleared)")
    def fill_overview(s):
        try: p = s.problem()
        except Exception: p = None
        tb = s.ov; tb.setSortingEnabled(False); tb.setRowCount(len(s.raw.get("run", [])))
        for i, own in enumerate(s.raw.get("run", [])):
            r = own["id"]; c = p.runs.get(r) if p else None; db = s.dbrows.get(r)
            try: vals = [r, own.get("extends", ""), ",".join(map(str, own.get("depends", []))), ",".join(c["alphabet"]), ",".join(c.get("new", [])), problems.n_slots(c), problems.raw_space(c), problems.filtered_space(c),
                         c.get("model", {}).get("engine", "") + ("" if c.get("model", {}).get("engine") in problems.ENGINES and not problems.ENGINES[c["model"]["engine"]]["check"](c) else " (cannot run)"),
                         round(db["pct"], 1) if db else None, db["flying"] if db else None, problems.run_hash(c), "yes" if s.saved_hash(r) != problems.run_hash(c) else ""]
            except Exception as e: vals = [r] + [""] * 11 + [f"error: {e}"]
            for j, v in enumerate(vals):
                it = Num(v, "" if v is None else (f"{v:,}" if isinstance(v, int) and j in (6, 7) else str(v))); tb.setItem(i, j, it)
        tb.setSortingEnabled(True); tb.resizeColumnsToContents()
    def status(s, schedule=True):
        s.st.setText(("<b style='color:#c60'>unsaved</b>" + (f" <small>(autosaved {s.autosaved})</small>" if s.autosaved else "")) if s.dirty else "saved")
        if schedule:
            if s.dirty: s.at.start(1500)
            elif s.autosaved: s.at.stop(); s.drop_autosave()   # only an autosave of this session (a kept older one survives: Cancel at the restore offer)
        s.on_dirty(s.dirty); s.buttons()
    def buttons(s):
        """enable only what applies now."""
        has = bool(s.raw); run = s.sel_run() is not None
        s.sv.setEnabled(s.dirty); s.rv.setEnabled(s.dirty)
        s.btn["Undo"].setEnabled(s.hpos > 0); s.btn["Redo"].setEnabled(0 <= s.hpos < len(s.hist) - 1); s.btn["Changes..."].setEnabled(s.dirty)
        for t in ("Copy...", "Delete...", "Folder", "Load .bak", "Add run", "Import run..."): s.btn[t].setEnabled(has)
        for t in ("Copy run", "Remove run", "up", "down"): s.btn[t].setEnabled(run)
    def apply_filter(s):
        t = s.filt.text().strip().lower()
        for r in s.raw.get("run", []):
            it = s.items.get(r.get("id"))
            if it: it.setHidden(bool(t) and t not in it.text(0).lower())
    def new_problem(s, src=None):
        n, ok = QInputDialog.getText(s, "New problem", "folder name (problem/<name>/problem.toml):")
        n = n.strip()
        if not ok or not n: return
        if not n.replace("_", "").replace("-", "").isalnum(): return QMessageBox.warning(s, "New problem", "letters, digits, - and _ only")
        p = os.path.join(problems.PROBLEMS, n, "problem.toml")
        if os.path.exists(p): return QMessageBox.warning(s, "New problem", "exists")
        raw = copy.deepcopy(src) if src else template(n)
        raw["problem"]["name"] = n
        if src: raw.setdefault("results", {})["db"] = "results.sqlite3"   # never share the source's results
        if not s.ask_discard(): return
        problems.save(p, raw, HEADER); s.pc.addItem(n, p); s.pc.setCurrentIndex(s.pc.count() - 1); s.path = None; s.dirty = False; s.open(p); s.log(f"BF problems: created {p}")
    def copy_problem(s):
        if s.raw: s.new_problem(s.raw)
    def delete_problem(s):
        if not s.path: return
        d = os.path.dirname(s.path); n = os.path.basename(d)
        if QMessageBox.question(s, "Delete problem", f"Move problem '{n}' ({d}) to problem/.trash/? Result databases outside the folder are not touched.") != QMessageBox.Yes: return
        t = os.path.join(problems.PROBLEMS, ".trash"); os.makedirs(t, exist_ok=True); shutil.move(d, os.path.join(t, f"{n}_{time.strftime('%Y%m%d_%H%M%S')}"))
        s.pc.removeItem(s.pc.currentIndex()); s.path = None; s.dirty = False; s.raw = {}; s.autosaved = None; s.log(f"BF problems: moved {n} to .trash (Restore deleted... brings it back)")
        if s.pc.count(): s.open(s.pc.itemData(0))
        else: s.nav.clear(); s.status()
    def folder(s):
        if s.path:
            import subprocess; subprocess.Popen(["xdg-open", os.path.dirname(s.path)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    # ---- navigation
    def rebuild(s, keep=None):
        cur = keep if keep is not None else (s.nav.currentItem().data(0, Qt.UserRole) if s.nav.currentItem() else "problem")
        s.nav.blockSignals(True); s.nav.clear(); s.items = {}
        for k, t in (("problem", "Problem"), ("defaults", "Defaults"), ("alphabets", "Alphabets"), ("prunes", "Prunes"), ("launcher", "Launcher")):
            it = QTreeWidgetItem([t]); it.setData(0, Qt.UserRole, k); s.nav.addTopLevelItem(it); s.items[k] = it
        rr = QTreeWidgetItem(["Runs"]); rr.setData(0, Qt.UserRole, "runs"); s.nav.addTopLevelItem(rr); rr.setExpanded(True)
        for r in s.raw.get("run", []):
            it = QTreeWidgetItem([""]); it.setData(0, Qt.UserRole, r.get("id")); rr.addChild(it); s.items[r.get("id")] = it
        s.label_runs(); s.apply_filter(); s.nav.blockSignals(False)
        s.nav.setCurrentItem(s.items.get(cur) or s.items["problem"]); s.nav_go(s.nav.currentItem())
    def label_runs(s):
        try: p = s.problem()
        except Exception: p = None
        for r in s.raw.get("run", []):
            it = s.items.get(r.get("id"))
            if not it: continue
            c = p.runs.get(r.get("id")) if p else None
            db = s.dbrows.get(r.get("id"))
            it.setText(0, f"Run {r.get('id')}" + (f": {','.join(c['alphabet'])}" if c else "") + (f"  (extends {r['extends']})" if "extends" in r else "")
                       + (f"  [{db['pct']:.0f}%, {db['flying']} fly]" if db else ""))
            it.setToolTip(0, "[done % of the raw space, flying machines found] from the results db" if db else "no results in the db for this run")
    def nav_go(s, it, *_):
        if not it: return
        s.buttons()
        k = it.data(0, Qt.UserRole)
        if k == "runs": s.fill_overview(); s.stack.setCurrentWidget(s.pages["runs"]); return
        if k == "problem": s.load_problem_page()
        elif k == "defaults": s.raw.setdefault("defaults", {}); s.defp.load(s.raw["defaults"], {}, "Defaults")
        elif k == "alphabets": s.load_sets()
        elif k == "prunes": s.prp.fill([[n, v.get("status", ""), v.get("text", "")] for n, v in s.raw.get("prunes", {}).items()])
        elif k == "launcher": s.load_launcher()
        else:
            own = next(r for r in s.raw["run"] if r.get("id") == k)
            try: base = {kk: vv for kk, vv in s.problem().runs[own["extends"]].items() if not kk.endswith("_note")} if "extends" in own else s.raw.get("defaults", {})
            except Exception: base = s.raw.get("defaults", {})
            s.runp.load(own, base, f"Run {k}"); k = "run"
        s.stack.setCurrentWidget(s.pages[k])
    def val_go(s, it, *_):
        w = it.text(1)
        if w.startswith("run "):
            try: s.nav.setCurrentItem(s.items[int(w.split()[1])])
            except (KeyError, ValueError): pass
        elif w.startswith("alphabets"): s.nav.setCurrentItem(s.items["alphabets"])
        elif w.startswith("prunes"): s.nav.setCurrentItem(s.items["prunes"])
        elif w == "problem": s.nav.setCurrentItem(s.items["problem"])

    # ---- runs
    def sel_run(s):
        it = s.nav.currentItem(); k = it.data(0, Qt.UserRole) if it else None
        return next((r for r in s.raw.get("run", []) if r.get("id") == k), None)
    def add_run(s, src=None):
        if not s.raw: return
        rs = s.raw.setdefault("run", []); nid = max([r["id"] for r in rs], default=0) + 1
        if src: r = copy.deepcopy(src); r["id"] = nid
        else:
            last = rs[-1]["id"] if rs else None
            r = {"id": nid}
            if last: r.update(extends=last, depends=[last], new=[])
            else: r.update(depends=[], new=[])   # first run: everything else inherited from Defaults
        rs.append(r); s.changed(rebuild=True, keep=nid)
    def copy_run(s):
        r = s.sel_run()
        if r: s.add_run(r)
    def remove_run(s):
        r = s.sel_run()
        if not r: return
        users = [x["id"] for x in s.raw["run"] if x.get("extends") == r["id"] or r["id"] in x.get("depends", [])]
        if users: return QMessageBox.warning(s, "Remove run", f"runs {users} extend or depend on run {r['id']}: change them first")
        if QMessageBox.question(s, "Remove run", f"Remove run {r['id']} from the config? (results in the db are not touched)") != QMessageBox.Yes: return
        s.raw["run"].remove(r); s.changed(rebuild=True, keep="runs")
    def move_run(s, d):
        r = s.sel_run()
        if not r: return
        rs = s.raw["run"]; i = rs.index(r); j = i + d
        if 0 <= j < len(rs): rs[i], rs[j] = rs[j], rs[i]; s.changed(rebuild=True, keep=r["id"])

    # ---- problem / alphabets / prunes / launcher pages
    def load_problem_page(s):
        pr = s.raw.setdefault("problem", {})
        for k, w in s.pf.items():
            w.blockSignals(True); (w.setPlainText if isinstance(w, QPlainTextEdit) else w.setText)(str(pr.get(k, ""))); w.blockSignals(False)
        res = s.raw.setdefault("results", {}); s.db.setText(res.get("db", "")); s.codes.fill([[k, v] for k, v in res.get("codes", {}).items()])
    def set_problem(s, k):
        w = s.pf[k]; s.raw.setdefault("problem", {})[k] = w.toPlainText() if isinstance(w, QPlainTextEdit) else w.text(); s.changed()
    def set_results(s):
        res = s.raw.setdefault("results", {}); res["db"] = s.db.text().strip(); res["codes"] = {r[0].strip(): num(r[1].strip()) for r in s.codes.rows() if r[0].strip()}; s.changed()
    def pick_db(s):
        p = QFileDialog.getSaveFileName(s, "Results database", os.path.dirname(s.path), "SQLite (*.sqlite3 *.db)", options=QFileDialog.DontConfirmOverwrite)[0]
        if p: s.db.setText(os.path.relpath(p, os.path.dirname(s.path))); s.set_results()
    def load_sets(s):
        cur = s.sets.currentItem().text() if s.sets.currentItem() else None
        s.sets.blockSignals(True); s.sets.clear(); s.sets.addItems(list(s.raw.setdefault("alphabets", {}))); s.sets.blockSignals(False)
        its = s.sets.findItems(cur, Qt.MatchExactly) if cur else []
        s.sets.setCurrentItem(its[0] if its else s.sets.item(0)); s.show_set(s.sets.currentItem().text() if s.sets.currentItem() else None)
    def show_set(s, name):
        s.cur_set = name; s.codesw.fill([[k, v] for k, v in s.raw.get("alphabets", {}).get(name, {}).items()] if name else [])
    def set_codes(s, rows):
        if s.cur_set is None: return
        s.raw["alphabets"][s.cur_set] = {r[0].strip(): r[1].strip() for r in rows if r[0].strip()}; s.changed()
    def mark_blocks(s, tb, col):
        for i in range(tb.rowCount()):
            it = tb.item(i, col)
            if not it: continue
            why = problems.block_ok(it.text()); it.setBackground(QColor(COLORS["error"]) if why else QColor(0, 0, 0, 0)); it.setToolTip(why or "double-click: block picker")
    def pick_code(s, r):
        it = s.codesw.tb.item(r, 1); b = pick_block(s, it.text() if it else "")
        if b: s.codesw.tb.setItem(r, 1, QTableWidgetItem(b))
    def add_set(s):
        n, ok = QInputDialog.getText(s, "Alphabet set", "name:")
        if ok and n.strip() and n.strip() not in s.raw["alphabets"]: s.raw["alphabets"][n.strip()] = {}; s.changed(); s.load_sets()
    def rename_set(s):
        o = s.cur_set
        if not o: return
        n, ok = QInputDialog.getText(s, "Rename set", "new name:", text=o); n = n.strip()
        if not ok or not n or n == o or n in s.raw["alphabets"]: return
        s.raw["alphabets"] = {(n if k == o else k): v for k, v in s.raw["alphabets"].items()}
        for sec in [s.raw.get("defaults", {})] + s.raw.get("run", []):
            if sec.get("alphabet_set") == o: sec["alphabet_set"] = n
        s.cur_set = n; s.changed(); s.load_sets()
    def remove_set(s):
        o = s.cur_set
        if not o: return
        used = [f"run {r['id']}" for r in s.raw.get("run", []) if r.get("alphabet_set") == o] + (["defaults"] if s.raw.get("defaults", {}).get("alphabet_set") == o else [])
        if used: return QMessageBox.warning(s, "Remove set", f"used by {used}")
        del s.raw["alphabets"][o]; s.changed(); s.load_sets()
    def set_prunes(s, rows):
        old = s.raw.get("prunes", {}); new = {}
        for n, st, t in rows:
            if n.strip(): new[n.strip()] = dict(old.get(n.strip(), {}), status=st.strip(), text=t)
        s.raw["prunes"] = new; s.changed()
    def load_launcher(s):
        L = s.raw.get("launcher", {})
        for k, w in s.lf.items(): w.setText(" ".join(L.get(k, [])) if k == "status" else str(L.get(k, "")))
        s.opt.fill([[o.get(k, "") for k in ("flag", "type", "default", "min", "max", "omit", "help", "from")] for o in L.get("option", [])])
    def set_launcher(s):
        L = s.raw.setdefault("launcher", {})
        for k, w in s.lf.items():
            t = w.text().strip()
            if not t: L.pop(k, None)
            else: L[k] = t.split() if k == "status" else num(t) if k.startswith("default_") else t
        opts = []
        for r in s.opt.rows():
            if not r[0].strip(): continue
            o = {"flag": r[0].strip(), "type": r[1].strip() or "str"}
            for k, x in zip(("default", "min", "max", "omit"), r[2:6]):
                x = x.strip()
                if x == "": continue
                o[k] = (x.lower() == "true") if o["type"] == "bool" and k == "default" else num(x) if x != "cpus-2" else x
            if r[6].strip(): o["help"] = r[6].strip()
            if len(r) > 7 and r[7].strip(): o["from"] = r[7].strip()
            opts.append(o)
        L["option"] = opts
        if not L.get("option") and len(L) == 1: s.raw.pop("launcher")
        s.changed()

    # ---- validation
    def validate(s):
        s.val.clear()
        if not s.raw: s.vs = []; return
        vs = problems.validate(s.raw, os.path.dirname(s.path))
        try:
            p = s.problem()
            for r, c in p.runs.items():
                db = s.dbrows.get(r); old = s.saved_hash(r)
                if db and db.get("run_hash") and db["run_hash"] != problems.run_hash(c): vs.append(("warning", f"run {r}", f"its results ({db['pct']:.1f}% done) were produced by definition {db['run_hash']} (stored in the db), the config now hashes to {problems.run_hash(c)}: the generic driver refuses to resume it"))
                elif db and old and old != problems.run_hash(c): vs.append(("warning", f"run {r}", f"has results ({db['pct']:.1f}% done) but its definition changed since the last save: stored results belong to the old definition"))
                if db and db["total"] != problems.raw_space(c): vs.append(("warning", f"run {r}", f"results db raw total {db['total']:,} differs from the config's raw space {problems.raw_space(c):,}"))
        except Exception: pass
        s.vs = sorted(vs, key=lambda v: ("error", "warning", "info").index(v[0])); s.fill_val(); s.label_runs()
    def fill_val(s):
        s.val.clear()
        for lvl, where, msg in s.vs:
            if not s.vshow[lvl].isChecked(): continue
            it = QTreeWidgetItem([lvl, where, msg]); it.setBackground(0, QColor(COLORS[lvl])); it.setForeground(0, QColor("black")); it.setToolTip(2, msg); s.val.addTopLevelItem(it)
        n = {l: sum(v[0] == l for v in s.vs) for l in COLORS}
        for l, cb in s.vshow.items(): cb.setText(f"{l}s ({n[l]})")
        s.val.setHeaderLabels(["level", "where", f"message  ({n['error']} errors, {n['warning']} warnings, {n['info']} info)"])
