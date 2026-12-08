#!/usr/bin/env python3
"""UM test bench GUI (PySide6). Run with testing/.venv/bin/python testing/gui.py"""
import os, sys, json, shutil, re, csv, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); CASES = os.path.join(HERE, 'cases'); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, 'tools'))
from PySide6.QtCore import QThread, Signal, QTimer, Qt, QSettings, QEvent, QRect, QObject, Slot
from PySide6.QtGui import QColor, QFontDatabase, QShortcut, QKeySequence, QGuiApplication, QAction
from PySide6.QtWidgets import (QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QTableWidget, QTableWidgetItem,
    QPlainTextEdit, QDialog, QFormLayout, QLineEdit, QSpinBox, QFileDialog, QMessageBox, QAbstractItemView, QSplitter, QCheckBox, QLabel, QTabWidget, QStyledItemDelegate,
    QListWidget, QComboBox, QFrame, QScrollArea, QInputDialog, QProgressBar)
import run_case, viewer, litematic, watcher
sys.path.insert(0, os.path.join(HERE, 'bruteforce')); from resultstab import ResultsTab   # read-only browser of a brute-force results db (Problem config)
from extracttab import ExtractTab   # brute-force candidates -> small shareable file
from posttab import PostTab   # brute-force results -> irreducible equivalence classes (postanalysis.py, C runner umpost)
from managetab import ManageTab   # start / watch / stop brute-force searches
from problemtab import ProblemTab   # define brute-force Problems and Runs (problem.toml editor)
from render3d import view3d, textures
HAS3D = view3d.available()
def use3d(): return HAS3D and QSettings('um', 'testbench').value('tex3d', 'true') == 'true'
def mkview(path, hl=None, target=None):
    """Textured deepslate viewer (render3d/) if enabled and available, else the matplotlib one (viewer.py)."""
    return view3d.Viewer3D(path, hl, target) if use3d() else viewer.Viewer(path, hl)
def highlight(v, p):
    if hasattr(v, 'set_highlight'): v.set_highlight(p)
    else: v.hl = tuple(p) if p else None; v.draw(v.sl.value())
COL = {'valid': '#c8f7c5', 'nomatch': '#ffd9a0', 'error': '#f7b5b5'}
PAR = 10   # cases run in parallel (each case also runs its trigger runs in parallel inside Lean)
P = lambda n, f='result.json': os.path.join(CASES, n, f)
def result(n):
    try: return json.load(open(P(n)))
    except Exception: return {}
def scenario(n):
    try: return json.load(open(P(n, 'scenario.json')))
    except Exception: return {}
def natkey(t): return [(0, int(x), '') if x.isdigit() else (1, 0, x.lower()) for x in re.split(r'(\d+)', t) if x]

def selectable(w):
    """make every label of widget w selectable/copyable (an app-wide event filter crashes PySide with QtWebEngine)."""
    for l in w.findChildren(QLabel): l.setTextInteractionFlags(l.textInteractionFlags() | Qt.TextSelectableByMouse)
    return w

def _box(icon, buttons):
    def f(parent, title, text, *_a, **_k):
        m = QMessageBox(icon, title, text, buttons, parent); m.setTextInteractionFlags(Qt.TextSelectableByMouse); return m.exec()
    return staticmethod(f)
# message boxes with selectable text (same call signature as the static helpers used here)
QMessageBox.information = _box(QMessageBox.Information, QMessageBox.Ok); QMessageBox.critical = _box(QMessageBox.Critical, QMessageBox.Ok)
QMessageBox.question = _box(QMessageBox.Question, QMessageBox.Yes | QMessageBox.No)

def copy_cells(tb):
    """Ctrl+C on a table: selected cells as tab-separated text."""
    ix = sorted((i.row(), i.column()) for i in tb.selectedIndexes())
    if not ix: return
    rows = {}
    for r, c in ix: rows.setdefault(r, []).append(tb.item(r, c).text() if tb.item(r, c) else '')
    QGuiApplication.clipboard().setText('\n'.join('\t'.join(v) for _, v in sorted(rows.items())))

def details(n):
    """optional free text of case n (credit, source, ...): details.txt in the case folder."""
    try: return open(P(n, 'details.txt')).read().strip()
    except OSError: return ''

class Console(QLineEdit):
    """console-style status line: shows one message, wheel scrolls the history (latest = last); subtle outline."""
    def __init__(s):
        super().__init__(); s.setReadOnly(True); s.h = []; s.i = -1; s.setToolTip('status history: scroll the wheel for older messages')
        s.setStyleSheet('QLineEdit { border: 1px solid palette(mid); border-radius: 3px; padding: 1px 4px; background: transparent; }')
    def log(s, m): s.h = (s.h + [time.strftime('%H:%M:%S  ') + m])[-2000:]; s.go(len(s.h) - 1)
    def go(s, i): s.i = max(0, min(len(s.h) - 1, i)); s.setText(s.h[s.i] if s.h else ''); s.setCursorPosition(0)
    def wheelEvent(s, e): s.go(s.i + (-1 if e.angleDelta().y() > 0 else 1)); e.accept()

class Item(QTableWidgetItem):
    """Table cell sorted naturally ('2' < '10')."""
    def __lt__(s, o): return natkey(s.text()) < natkey(o.text())

class Worker(QThread):
    done = Signal(str); fail = Signal(str)
    def __init__(s, names): super().__init__(); s.names = names
    def run(s):
        try: run_case.build()
        except Exception as e: s.fail.emit(str(e)); return
        with ThreadPoolExecutor(PAR) as ex:
            for f in [ex.submit(lambda n=n: (run_case.run(n), n)[1]) for n in s.names]: f.add_done_callback(lambda f: s.done.emit(f.result()))

class Add(QDialog):
    """Add test; with `n` given: edit test n (prefilled; files default to the case's own copies)."""
    def __init__(s, p, n=None):
        super().__init__(p); s.setWindowTitle('Edit test - ' + n if n else 'Add test'); f = QFormLayout(s); s.name = QLineEdit(n or ''); s.mx = QSpinBox(); s.mx.setRange(1, 100000)
        s.mx.setValue(scenario(n).get('max_ticks', 20) if n else 20); f.addRow('Name', s.name); s.f = {}
        for k in ('start', 'end'):
            e = QLineEdit(P(n, k + '.litematic') if n and os.path.exists(P(n, k + '.litematic')) else ''); b = QPushButton('Browse')
            if k == 'end': e.setPlaceholderText('optional: empty = the period finder decides')
            r = QHBoxLayout(); r.addWidget(e); r.addWidget(b); f.addRow(k + ' .litematic', r); s.f[k] = e
            b.clicked.connect(lambda _=0, e=e, k=k: s.pick(e, k))
        f.addRow('Max ticks', s.mx); s.det = QPlainTextEdit(details(n) if n else ''); s.det.setPlaceholderText('optional: credit, source, more details...'); s.det.setFixedHeight(70); f.addRow('Details', s.det)
        s.run = False; r = QHBoxLayout()
        for t, go in (('Save' if n else 'Add', False), ('Save + run' if n else 'Add + run', True)): b = QPushButton(t); b.clicked.connect(lambda _=0, go=go: s.finish(go)); r.addWidget(b)
        f.addRow(r); s.resize(650, 10); selectable(s)
    def finish(s, go): s.run = go; s.accept()

    def pick(s, e, k):
        p = QFileDialog.getOpenFileName(s, k + ' .litematic', e.text() or lastdir(), 'Litematic (*.litematic)')[0]
        if p: e.setText(p); setdir(p)

class Batch(QDialog):
    def __init__(s, p, files):
        super().__init__(p); s.setWindowTitle('Add test batch'); v = QVBoxLayout(s); g = {}
        for f in files:
            m = re.fullmatch(r'(\d+)([se])\.litematic', os.path.basename(f), re.I)
            if m: g.setdefault(int(m[1]), {}).setdefault(m[2].lower(), []).append(f)
        s.pairs = {n: (d['s'][0], d['e'][0] if d.get('e') else None) for n, d in sorted(g.items()) if len(d.get('s', [])) == 1 and len(d.get('e', [])) <= 1}
        un = [f for n, d in g.items() if n not in s.pairs for l in d.values() for f in l] + [f for f in files if not re.fullmatch(r'\d+[se]\.litematic', os.path.basename(f), re.I)]
        t = QPlainTextEdit('Pairs (%d):\n' % len(s.pairs) + '\n'.join('  %d: %s + %s' % (n, os.path.basename(a), os.path.basename(b) if b else '(no end: period finder)') for n, (a, b) in s.pairs.items())
                           + '\n\nUnpaired / ignored (%d):\n' % len(un) + '\n'.join('  ' + os.path.basename(f) for f in un)); t.setReadOnly(True); v.addWidget(t)
        f = QFormLayout(); s.pre = QLineEdit(); s.mx = QSpinBox(); s.mx.setRange(1, 100000); s.mx.setValue(20); s.run = QCheckBox('Run after creating'); s.run.setChecked(True)
        f.addRow('Name prefix', s.pre); f.addRow('Max ticks', s.mx); f.addRow(s.run); v.addLayout(f); ok = QPushButton('Create %d cases' % len(s.pairs)); ok.clicked.connect(s.accept); v.addWidget(ok); s.resize(550, 450); selectable(s)

class Trig(QDialog):
    """Pick the trigger by hand: candidate blocks of start.litematic (start-schematic coords), kind, live highlight in a viewer."""
    KIND = [('fire', 'observer fires (tick 2)'), ('update', 'block update to this block (e.g. a piston)'), ('redstone_block', 'place redstone block here')]
    def __init__(s, p, n):
        super().__init__(p); s.setWindowTitle('Trigger - ' + n); v = QVBoxLayout(s); s.sc = scenario(n)
        bl = litematic.read(P(n, 'start.litematic')); rank = {'observer': 0, 'piston': 1, 'sticky_piston': 1}
        s.cand = sorted(bl, key=lambda b: (rank.get(b[3], 2), b[:3]))
        v.addWidget(QLabel('Current: %s   (empty = automatic observer runs only)' % (json.dumps(s.sc.get('triggers', [])) or '-')))
        s.ls = QListWidget(); v.addWidget(s.ls)
        for x, y, z, nm, pr in s.cand: s.ls.addItem('%4d %4d %4d  %s%s' % (x, y, z, nm, ' ' + ','.join('%s=%s' % kv for kv in sorted(pr.items())) if pr else ''))
        f = QFormLayout(); v.addLayout(f); s.kd = QComboBox(); [s.kd.addItem(t, k) for k, t in s.KIND]; f.addRow('Kind', s.kd)
        s.auto = QCheckBox('Also run the automatic per-observer runs'); s.auto.setChecked(s.sc.get('auto_observers', True)); f.addRow(s.auto)
        s.add = QCheckBox('Add to existing triggers (else replace)'); f.addRow(s.add)
        r = QHBoxLayout(); v.addLayout(r)
        for t, c in (('Set + run', s.accept), ('Clear triggers + run', s.clear), ('Cancel', s.reject)): b = QPushButton(t); b.clicked.connect(c); r.addWidget(b)
        s.vw = mkview(P(n, 'start.litematic')); s.vw.show(); s.ls.currentRowChanged.connect(s.hl); s.finished.connect(lambda _: s.vw.close())
        if hasattr(s.vw, 'blockClicked'): s.vw.blockClicked.connect(s.pick)   # click a block in the 3D view = select it in the list
        s.cleared = False; s.resize(560, 520)
        if s.cand: s.ls.setCurrentRow(0)
        selectable(s)
    def hl(s, i):
        b = s.cand[i]; highlight(s.vw, b[:3])
        s.kd.setCurrentIndex(0 if b[3] == 'observer' else 1)
    def pick(s, x, y, z, _st):
        for i, b in enumerate(s.cand):
            if tuple(b[:3]) == (x, y, z): s.ls.setCurrentRow(i)
    def clear(s): s.cleared = True; s.accept()
    def save(s, n):
        t = [] if s.cleared or not s.add.isChecked() else s.sc.get('triggers', [])
        i = s.ls.currentRow()
        if not s.cleared and i >= 0:
            x, y, z = s.cand[i][:3]; k = s.kd.currentData()
            t = t + [{'x': x, 'y': y, 'z': z, 'kind': k} if k in ('fire', 'update') else {'x': x, 'y': y, 'z': z, 'block': k}]
        s.sc['triggers'] = t; s.sc['auto_observers'] = s.auto.isChecked()
        json.dump(s.sc, open(P(n, 'scenario.json'), 'w'), indent=1)

def lastdir(): return QSettings('um', 'testbench').value('dir', '')
def setdir(p): QSettings('um', 'testbench').setValue('dir', os.path.dirname(p))
def mkcase(n, a, b, mx, sc=None, text=''):
    """Create case n from litematics a, b (b None = no end, the period finder decides); `sc` = scenario fields to keep (edit); `text` = details.txt."""
    os.makedirs(P(n, '')); shutil.copy(a, P(n, 'start.litematic'))
    if b: shutil.copy(b, P(n, 'end.litematic'))
    if text.strip(): open(P(n, 'details.txt'), 'w').write(text.strip() + '\n')
    sc = dict(sc or {'triggers': [], 'notes': ''}, name=n, max_ticks=mx)
    json.dump(sc, open(P(n, 'scenario.json'), 'w'), indent=1)

def stats(n):
    """stats.json written by run_case.run (trusted source); {} if the case was not run since stats existed."""
    try: return json.load(open(P(n, 'stats.json')))
    except Exception: return {}
MOT = {'periodic': '#c8f7c5', 'oscillates': '#d8e4ff', 'settles': '#eeeeee', 'none': '#ffd9a0'}
# (header, stats key, format, tooltip)
SCOL = [('case', 'case', '%s', ''), ('verdict', 'verdict', '%s', ''), ('motion', 'motion', '%s', 'periodic = repeats up to a translation; settles = stops changing; oscillates = repeats in place'),
        ('speed b/s', 'bps', '%.3f', 'blocks/s = 20 * |disp|_1 / period'), ('vs max 80/13', 'ratio', '%.1f%%', 'speed / (80/13 = 6.154 b/s), the proved maximum'),
        ('period', 'period', '%d', 'ticks per cycle'), ('disp/period', 'disp', '%s', 'translation per period (x,y,z)'), ('from tick', 'start', '%d', 'periodic from this tick on (start-up transient before)'),
        ('cycles', 'cycles', '%.1f', 'periods observed in the trace'), ('1st match', 'first_match', '%d', 'first tick equal to end.litematic'),
        ('match period', 'match_period', '%d', 'matching ticks repeat with this period'), ('#match', 'n_matches', '%d', ''),
        ('sim tk/s', 'sim_tps', '%d', 'simulated ticks / pure Lean simulation time (SIMTIME, all runs, parallel)'),
        ('wall tk/s', 'wall_tps', '%.0f', 'simulated ticks / wall time incl. process start, parsing, output'),
        ('sim s', 'sim_s', '%.4f', ''), ('wall s', 'wall_s', '%.3f', ''), ('runs x ticks', None, '', ''), ('trigger', 'trigger', '%s', ''), ('stats time', 'timestamp', '%s', '')]

class Bar(QStyledItemDelegate):
    """'vs max' cell: bar proportional to speed / max speed."""
    def paint(s, p, o, i):
        v = i.data(Qt.UserRole)
        if isinstance(v, (int, float)):
            p.save(); r = o.rect.adjusted(2, 3, -2, -3); p.fillRect(r, QColor('#e8e8e8'))
            p.fillRect(QRect(r.x(), r.y(), int(r.width() * min(v, 1)), r.height()), QColor('#3a9a4a' if v <= 1 else '#d03030')); p.restore()
            o.backgroundBrush = Qt.NoBrush
        super().paint(p, o, i)

class SItem(QTableWidgetItem):
    """sorts by its UserRole key (numbers numerically, text naturally, missing last)."""
    def __lt__(s, o):
        k = lambda it: (1, 0) if it.data(Qt.UserRole) is None else ((0, it.data(Qt.UserRole)) if isinstance(it.data(Qt.UserRole), (int, float)) else (0, natkey(str(it.data(Qt.UserRole)))))
        try: return k(s) < k(o)
        except TypeError: return str(k(s)) < str(k(o))

class StatsTab(QWidget):
    def __init__(s):
        super().__init__(); v = QVBoxLayout(s); s.sum = QLabel(); s.sum.setTextFormat(Qt.RichText); s.sum.setWordWrap(True); v.addWidget(s.sum)
        s.tb = QTableWidget(0, len(SCOL)); s.tb.setHorizontalHeaderLabels([c[0] for c in SCOL]); s.tb.setSortingEnabled(True)
        for j, c in enumerate(SCOL): s.tb.horizontalHeaderItem(j).setToolTip(c[3])
        s.tb.setEditTriggers(QAbstractItemView.NoEditTriggers); s.tb.setSelectionBehavior(QAbstractItemView.SelectRows); s.tb.setAlternatingRowColors(True)
        s.tb.setFont(QFontDatabase.systemFont(QFontDatabase.FixedFont)); s.tb.setItemDelegateForColumn(4, Bar(s.tb)); s.tb.verticalHeader().hide()
        s.tb.sortByColumn(0, Qt.AscendingOrder); v.addWidget(s.tb); s.rows = []
    def load(s, names):
        s.rows = [r for r in (stats(n) for n in names) if r]; tb = s.tb; tb.setSortingEnabled(False); tb.setRowCount(len(s.rows))
        for i, r in enumerate(s.rows):
            for j, (_, k, f, _t) in enumerate(SCOL):
                v = r.get(k) if k else r.get('runs', 0) * r.get('max_ticks', 0)
                if k in ('bps', 'ratio', 'disp', 'cycles', 'period') and r.get('motion') == 'settles': v = None   # only 'from tick' (settle time) is meaningful
                t = '%d x %d' % (r.get('runs', 0), r.get('max_ticks', 0)) if not k else (('' if r.get('motion') == 'settles' else '-') if v is None else (f % (v * 100 if k == 'ratio' else v) if not isinstance(v, list) else '(%d,%d,%d)' % tuple(v)))
                it = SItem(t); it.setData(Qt.UserRole, v if not isinstance(v, list) else sum(map(abs, v)))
                if f not in ('%s', '') or isinstance(v, (int, float)): it.setTextAlignment(Qt.AlignRight | Qt.AlignVCenter)
                col = COL.get(r.get('verdict')) if k == 'verdict' else MOT.get(r.get('motion')) if k == 'motion' else None
                if col: it.setBackground(QColor(col)); it.setForeground(QColor('black'))
                tb.setItem(i, j, it)
        tb.setSortingEnabled(True); tb.resizeColumnsToContents()
        vd = [r['verdict'] for r in s.rows]; mv = [r for r in s.rows if r.get('motion') == 'periodic']; best = max(mv, key=lambda r: r['bps'], default=None)
        st = [r for r in s.rows if r.get('sim_s')]; ssum = sum(r['sim_s'] for r in st); tsum = sum(r['sim_ticks'] for r in st); wsum = sum(r.get('wall_s') or 0 for r in s.rows)
        s.sum.setText('<b>%d cases</b> (of %d; others: run them to write stats.json) &nbsp; <span style="background:%s;color:black">&nbsp;%d valid&nbsp;</span> <span style="background:%s;color:black">&nbsp;%d nomatch&nbsp;</span> <span style="background:%s;color:black">&nbsp;%d error&nbsp;</span>'
                      ' &nbsp;|&nbsp; %d moving machines, fastest: <b>%s</b> %s &nbsp;|&nbsp; %d ticks simulated: <b>%s sim tk/s</b>, %s wall tk/s'
                      % (len(s.rows), len(names), COL['valid'], vd.count('valid'), COL['nomatch'], vd.count('nomatch'), COL['error'], vd.count('error'), len(mv),
                         best['case'] if best else '-', '%.3f b/s = %.1f%% of 80/13' % (best['bps'], 100 * best['ratio']) if best else '', tsum,
                         '%.0f' % (tsum / ssum) if ssum else '-', '%.0f' % (sum(r['sim_ticks'] for r in s.rows) / wsum) if wsum else '-'))

class Drop(QListWidget):
    """pack list accepting dropped zip files / folders."""
    dropped = Signal(list)
    def __init__(s): super().__init__(); s.setAcceptDrops(True)
    def dragEnterEvent(s, e): e.acceptProposedAction() if e.mimeData().hasUrls() else e.ignore()
    def dragMoveEvent(s, e): e.acceptProposedAction() if e.mimeData().hasUrls() else e.ignore()
    def dropEvent(s, e): s.dropped.emit([u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]); e.acceptProposedAction()

class TexTab(QWidget):
    """Resource packs for the textured 3D viewer: render3d/textures.json -> rebuild render3d/vendor/assets.js."""
    def __init__(s):
        super().__init__(); v = QVBoxLayout(s); S = textures.settings()
        lb = QLabel('<b>Resource packs</b> (zip or folder; drop them here; lower in the list = higher priority). Used: textures/block, models/block, blockstates.'); lb.setWordWrap(True); v.addWidget(lb)
        s.ls = Drop(); s.ls.dropped.connect(s.add); [s.ls.addItem(p) for p in S['packs']]; v.addWidget(s.ls, 1)
        r = QHBoxLayout(); v.addLayout(r)
        for t, c in (('Add zip...', lambda: s.add([QFileDialog.getOpenFileName(s, 'Resource pack zip', os.path.expanduser('~/Downloads'), 'Zip (*.zip)')[0]])),
                     ('Add folder...', lambda: s.add([QFileDialog.getExistingDirectory(s, 'Resource pack folder', os.path.expanduser('~/Downloads'))])),
                     ('Remove', lambda: [s.ls.takeItem(s.ls.row(i)) for i in s.ls.selectedItems()]), ('Up', lambda: s.mv(-1)), ('Down', lambda: s.mv(1))):
            b = QPushButton(t); b.clicked.connect(c); r.addWidget(b)
        r.addStretch()
        s.arrows = QCheckBox('Built-in: arrow on piston sides (points to the head)'); s.arrows.setChecked(S['arrows']); v.addWidget(s.arrows)
        s.moving = QCheckBox('Built-in: moving block (moving_piston) as a small translucent purple cube'); s.moving.setChecked(S['moving']); v.addWidget(s.moving)
        b = QPushButton('Save + rebuild textures'); b.clicked.connect(s.build); v.addWidget(b)
        s.log = QPlainTextEdit(); s.log.setReadOnly(True); s.log.setMaximumHeight(140); v.addWidget(s.log)
        lb = QLabel('Open 3D views keep the old textures; reopen them after a rebuild.'); lb.setWordWrap(True); v.addWidget(lb)
        for c in (s.arrows, s.moving): c.setMinimumWidth(10)
    def add(s, ps):
        for p in ps:
            if p and (os.path.isdir(p) or p.endswith('.zip')) and not s.ls.findItems(p, Qt.MatchExactly): s.ls.addItem(p)
    def mv(s, d):
        i = s.ls.currentRow(); j = i + d
        if 0 <= i < s.ls.count() and 0 <= j < s.ls.count(): s.ls.insertItem(j, s.ls.takeItem(i)); s.ls.setCurrentRow(j)
    def build(s):
        textures.save_settings({'packs': [s.ls.item(i).text() for i in range(s.ls.count())], 'arrows': s.arrows.isChecked(), 'moving': s.moving.isChecked()})
        s.log.clear()
        try: textures.build(log=s.log.appendPlainText)
        except Exception as e: s.log.appendPlainText('ERROR %s: %s' % (type(e).__name__, e))

class WatchWorker(QObject):
    """runs in its own QThread: one job at a time (queued signals), never raises."""
    status = Signal(str, str); done = Signal(str, object)
    def __init__(s): super().__init__(); s.dirs = {}
    def wdir(s, path, fresh):
        import tempfile
        if fresh and s.dirs.get(path): shutil.rmtree(s.dirs.pop(path), ignore_errors=True)
        if path not in s.dirs: s.dirs[path] = tempfile.mkdtemp(prefix='um_watch_')
        return s.dirs[path]
    def final(s, path, world, trig, d):
        tj, m, k = watcher.run_final(world, trig, d)
        s.done.emit(path, dict(world=world, trig=trig, trace=tj, m=m, ticks=k, waiting=False,
                               status='done (%d ticks)' % k, verdict=watcher.describe(m)))
    @Slot(str)
    def search(s, path):
        try:
            s.status.emit(path, 'reading'); watcher.build_once(); world = watcher.read_world(path); d = s.wdir(path, True)
            s.status.emit(path, 'searching trigger'); r = watcher.search(world, workdir=d)
            b = r['best']
            if b and b[1]['moved']:
                s.status.emit(path, 'simulating'); s.final(path, world, b[0], d)
            else:
                s.done.emit(path, dict(world=world, trig=None, trace=None, m=b[1] if b else None, waiting=True, status='waiting for trigger',
                                       verdict=watcher.describe(b[1]) if b else 'no candidate trigger'))
        except Exception as e: s.done.emit(path, dict(error='%s: %s' % (type(e).__name__, e), status='error: %s' % str(e)[:120], waiting=False))
    @Slot(str, object, object)
    def simulate(s, path, world, trig):
        try:
            s.status.emit(path, 'simulating'); s.final(path, world, trig, s.wdir(path, False))
        except Exception as e: s.done.emit(path, dict(error=str(e), status='error: %s' % str(e)[:120], waiting=False))
    def cleanup(s):
        for d in s.dirs.values(): shutil.rmtree(d, ignore_errors=True)
        s.dirs.clear()

class WatcherTab(QWidget):
    """Watcher: poll a schematics folder (read only), search a trigger for each new/modified file, play the prediction in the 3D viewer."""
    sig_search = Signal(str); sig_sim = Signal(str, object, object)
    def __init__(s):
        super().__init__(); s.q = QSettings('um', 'testbench'); s.ent = {}; s.rows = []; s.tracker = None; s.rx = None; s.viewer = None; s.cur = None
        v = QVBoxLayout(s); r = QHBoxLayout(); v.addLayout(r)
        s.dir = QLineEdit(s.q.value('watch_dir', watcher.DEFAULT_DIR)); s.re = QLineEdit(s.q.value('watch_re', watcher.DEFAULT_RE))
        s.dir.setToolTip('folder to watch (read only: nothing is written there)'); s.re.setToolTip('regex matched on the file name')
        br = QPushButton('Browse'); br.clicked.connect(s.browse); s.go = QPushButton('Start'); s.go.setCheckable(True); s.go.toggled.connect(s.toggle)
        for w in (QLabel('Folder'), s.dir, br, QLabel('Regex'), s.re, s.go): r.addWidget(w)
        r.setStretch(1, 3); r.setStretch(4, 1)
        s.tb = QTableWidget(0, 5); s.tb.setHorizontalHeaderLabels(['file', 'detected', 'status', 'trigger', 'verdict / speed'])
        s.tb.setSelectionBehavior(QAbstractItemView.SelectRows); s.tb.setEditTriggers(QAbstractItemView.NoEditTriggers); s.tb.horizontalHeader().setStretchLastSection(True)
        s.tb.doubleClicked.connect(lambda _: s.open()); v.addWidget(s.tb, 1)
        s.tb.setSelectionMode(QAbstractItemView.ExtendedSelection); s.added = None   # added(names): set by Win (refresh + run)
        r = QHBoxLayout(); v.addLayout(r)
        for t, tip, c in (('Open', 'open the prediction of the selected file in the 3D viewer', s.open),
                          ('Add files...', 'load files already in the folder (they are ignored at Start)', s.add_files),
                          ('Add to test bench', 'selected files -> test cases (start = file, end = same name ending in e, trigger + ticks found here)', s.to_bench)):
            b = QPushButton(t); b.setToolTip(tip); b.clicked.connect(c); r.addWidget(b)
        s.msg = QLabel('stopped'); s.msg.setWordWrap(True); s.msg.setMinimumWidth(10); r.addWidget(s.msg, 1)
        s.th = QThread(); s.wk = WatchWorker(); s.wk.moveToThread(s.th); s.sig_search.connect(s.wk.search); s.sig_sim.connect(s.wk.simulate)
        s.wk.status.connect(s.on_status); s.wk.done.connect(s.on_done); s.th.start()
        s.timer = QTimer(s); s.timer.timeout.connect(s.poll)
    def browse(s):
        p = QFileDialog.getExistingDirectory(s, 'Schematics folder', s.dir.text())
        if p: s.dir.setText(p)
    def toggle(s, on):
        if not on: s.timer.stop(); s.go.setText('Start'); s.msg.setText('stopped'); return
        try: s.rx = re.compile(s.re.text())
        except re.error as e: s.go.blockSignals(True); s.go.setChecked(False); s.go.blockSignals(False); s.msg.setText('bad regex: %s' % e); return
        s.q.setValue('watch_dir', s.dir.text()); s.q.setValue('watch_re', s.re.text())
        s.tracker = watcher.Tracker(); f = watcher.scan(s.dir.text(), s.rx); s.tracker.seen = dict(f); s.tracker.done = dict(f)   # files present at Start are not processed
        s.go.setText('Stop'); s.msg.setText('watching %s (%d existing files ignored)' % (s.dir.text(), len(f))); s.timer.start(1000)
    def poll(s):
        try:
            for p in s.tracker.poll(watcher.scan(s.dir.text(), s.rx)): s.add(p)
        except Exception as e: s.msg.setText('poll error: %s' % e)
    def add(s, p):
        e = s.ent.get(p)
        if e is None:
            e = s.ent[p] = dict(row=s.tb.rowCount()); s.tb.insertRow(e['row']); s.rows.append(p)
            for j, t in enumerate((os.path.basename(p), '', '', '', '')): s.tb.setItem(e['row'], j, QTableWidgetItem(t))
            s.tb.item(e['row'], 0).setToolTip(p)
        e.update(world=None, trace=None, trig=None)
        s.tb.item(e['row'], 1).setText(time.strftime('%H:%M:%S')); s.cell(p, 3, ''); s.cell(p, 4, ''); s.cell(p, 2, 'queued'); s.sig_search.emit(p)
    def cell(s, p, j, t): s.tb.item(s.ent[p]['row'], j).setText(t)
    def on_status(s, p, t):
        if p in s.ent: s.cell(p, 2, t)
    def on_done(s, p, r):
        e = s.ent.get(p)
        if e is None: return
        e.update(r); s.cell(p, 2, r['status']); s.cell(p, 3, watcher.trig_label(r['trig']) if r.get('trig') else ''); s.cell(p, 4, r.get('verdict', ''))
        if r.get('error'): s.tb.item(e['row'], 2).setToolTip(r['error']); return
        s.show(p, play=not r['waiting'])
    def open(s):
        i = s.tb.currentRow()
        if 0 <= i < len(s.rows): s.show(s.rows[i], play=True)
    def mk_viewer(s):
        if not HAS3D: raise RuntimeError('needs the textured 3D viewer (render3d/fetch_assets.py)')
        if s.viewer is None: s.viewer = view3d.Viewer3D(frames=[{'t': 0, 'label': '', 'blocks': [], 'log': []}], title='watcher'); s.viewer.triggerRequested.connect(s.pick_trigger)
        return s.viewer
    def show(s, p, play):
        """open/refresh the viewer on file p: its prediction trace, or (no trace yet) its start world so a trigger can be picked by right click."""
        e = s.ent[p]
        try:
            v = s.mk_viewer(); w = e.get('world')
            if e.get('trace'): fr = view3d.load(e['trace'])[0]
            elif w: fr = [{'t': 0, 'label': 'start world, right click a block: set trigger', 'blocks': [[*q, n + ('[' + ','.join('%s=%s' % kv for kv in sorted(pr.items())) + ']' if pr else '')] for q, (n, pr) in w.items()], 'log': []}]
            else: return s.msg.setText('nothing to show yet')
            s.cur = p; v.timer.stop(); v.setWindowTitle('UM 3D viewer - watcher: ' + os.path.basename(p)); v.set_frames(fr); v.follow.setChecked(len(fr) > 1)
            v.set_highlight(e['trig'][1:] if e.get('trig') else None); v.show(); v.raise_()
            if play and len(fr) > 1: v.play()
        except Exception as ex: s.cell(p, 2, 'error: %s' % str(ex)[:120])
    def pick_trigger(s, x, y, z, kind):
        e = s.ent.get(s.cur)
        if e and e.get('world'): s.cell(s.cur, 2, 'queued'); s.cell(s.cur, 3, '%s %d %d %d' % (kind, x, y, z)); e['trig'] = (kind, x, y, z); s.sig_sim.emit(s.cur, e['world'], (kind, x, y, z))
    def add_files(s):
        for p in QFileDialog.getOpenFileNames(s, 'Add schematics', s.dir.text(), 'Litematic (*.litematic)')[0]: s.add(p)
    def to_bench(s):
        """selected rows with a trigger -> cases: start = the file, end = <name minus trailing s>e.litematic next to it (none = period finder)."""
        new = []
        for i in sorted({ix.row() for ix in s.tb.selectedIndexes()}):
            p = s.rows[i]; e = s.ent[p]; b = os.path.basename(p)
            if not e.get('trig'): s.cell(p, 2, 'no trigger yet: not added'); continue
            stem = re.sub(r's?\.litematic$', '', b, flags=re.I); end = os.path.join(os.path.dirname(p), stem + 'e.litematic')
            if not os.path.exists(end): end = None   # no end schematic: the period finder decides
            n, ok = QInputDialog.getText(s, 'Add to test bench', 'Case name for %s (end: %s):' % (b, os.path.basename(end) if end else 'none, period finder'), text=stem)
            n = n.strip()
            if not ok or not n: continue
            if os.path.exists(P(n, '')): QMessageBox.critical(s, 'Add to test bench', 'case "%s" exists' % n); continue
            k, x, y, z = e['trig']
            t = {'x': x, 'y': y, 'z': z, 'kind': k} if k in ('fire', 'update') else {'x': x, 'y': y, 'z': z, 'block': k}
            mkcase(n, p, end, e.get('ticks') or 20, {'triggers': [t], 'auto_observers': False, 'notes': 'from watcher: %s' % b})
            s.cell(p, 2, 'added as case ' + n); new.append(n)
        if new and s.added: s.added(new)
        s.msg.setText('added %d case(s): %s' % (len(new), ', '.join(new) or '-'))
    def shutdown(s):
        s.timer.stop(); s.th.quit(); s.th.wait(5000); s.wk.cleanup()

def scroll(w):
    """page inside a scroll area, so the window can shrink below the page's minimum size."""
    sa = QScrollArea(); sa.setWidget(w); sa.setWidgetResizable(True); sa.setFrameShape(QFrame.NoFrame); return sa

HELP_TABS = {   # Others > Help > Tabs (2 lines max per tab)
    'Tests': 'Test cases (cases/<name>): verdict of the Lean engine vs the Minecraft end schematic.\nSelect + F5 runs, double-click opens the trace in the 3D viewer.',
    'Statistics': 'Per-case statistics (stats.json) with bars; Others > Export statistics writes them as CSV.',
    'Textures': 'Texture packs for the textured 3D viewer: add, order, rebuild.',
    'Watcher': 'Watches a folder of litematics, finds their trigger and adds them as test cases.',
    'BF problems': 'Define brute-force Problems and Runs (alphabet, geometry, constant blocks, trigger, win, records, prunes, engine), saved as problem.toml.\nLive validation, preview / sample simulation of any state, Launch hands the run to BF manage.',
    'BF manage': 'Start / stop a brute-force search of a Problem (problem.toml [launcher]) with memory/CPU caps; console with progress bar and y/n answers.\nDatabase files, sizes, per-run breakdown, status, backup copy.',
    'BF results': 'Read-only browser of a Problem\'s results db (problem.toml): runs vs config, death-time histogram, queries.\nDouble-click replays a state in 3D, right-click adds it as a test.',
    'BF extract': 'Pick candidates of a finished brute force (all flying machines + N random others per run) and export them\nwith fully built states (Problem config) to a small JSON to share; reopen such files to replay/add as tests.',
    'BF post analysis': 'Select results of a Problem\'s db and collapse them into irreducible equivalence classes (every trigger, each block removed /\nreplaced; same period + displacement). Double-click a class: replay its representative; dropdown: its original results.'}
HELP_USE = ('Menus: Alt + underlined letter, then the item letter. Tabs menu: go to / reopen any tab, Ctrl+W closes, Ctrl+Tab cycles.\n'
            'Add a test from start (+ optional end) .litematic, then Run tests > Run selected (F5); verdicts update live.\n'
            'Viewers open the start/end schematic or the simulated trace of the selected case; in the 3D view, pick a block to set the trigger.\n'
            'The bottom line is the log (mouse wheel scrolls the history); Ctrl+C copies selected table cells.\n'
            'Brute force: BF problems defines it, BF manage starts the search (pinhole/pinhole.py), BF results browses them, BF extract exports shareable candidates.')

class Win(QMainWindow):
    def __init__(s):
        super().__init__(); s.setWindowTitle('UM test bench'); s.resize(1150, 680); s.setMinimumSize(320, 220); s.wk = None; s.views = []; s.stamp = {}; s.left = 0
        s.tb = QTableWidget(0, 6); s.tb.setHorizontalHeaderLabels(['case', 'verdict', 'trigger', 'match ticks', 'last run', 'details'])
        s.tb.setSelectionBehavior(QAbstractItemView.SelectRows); s.tb.setEditTriggers(QAbstractItemView.NoEditTriggers); s.tb.horizontalHeader().setStretchLastSection(True)
        s.tb.setSortingEnabled(True); s.tb.sortByColumn(0, Qt.AscendingOrder)   # click a header: sort, click again: reverse
        s.tb.itemSelectionChanged.connect(s.detail); s.txt = QPlainTextEdit(); s.txt.setReadOnly(True); s.txt.setFont(QFontDatabase.systemFont(QFontDatabase.FixedFont))
        s.split = QSplitter(Qt.Vertical); s.split.addWidget(s.tb); s.split.addWidget(s.txt); s.st = StatsTab()
        s.tabs = QTabWidget(); s.tabs.setMovable(True); s.setCentralWidget(s.tabs); s.tabs.tabBar().installEventFilter(s)   # drag to reorder, middle click closes
        s.tx = TexTab(); s.wt = WatcherTab(); s.wt.added = lambda ns: (s.refresh(), s.bg(ns))
        s.pages = {'Tests': s.split, 'Statistics': s.st, 'Textures': scroll(s.tx), 'Watcher': scroll(s.wt)}
        # brute-force tabs: placeholders now, built after the window shows, once their results-db summaries are preloaded in parallel
        for t in ('BF problems', 'BF manage', 'BF results', 'BF extract', 'BF post analysis'): s.pages[t] = QLabel('loading %s ...' % t, alignment=Qt.AlignCenter)
        [s.tab(t) for t in s.pages]; s.tabs.setCurrentIndex(0); s.lazy_start()
        QShortcut(QKeySequence('Ctrl+Tab'), s, activated=lambda: s.tabs.setCurrentIndex((s.tabs.currentIndex() + 1) % max(1, s.tabs.count())))
        QShortcut(QKeySequence('Ctrl+Shift+Tab'), s, activated=lambda: s.tabs.setCurrentIndex((s.tabs.currentIndex() - 1) % max(1, s.tabs.count())))
        s.t = QTimer(s); s.t.timeout.connect(s.poll); s.t.start(1000); s.con = Console(); s.statusBar().addWidget(s.con, 1); s.pb = QProgressBar(); s.pb.setFixedWidth(170); s.pb.setFormat('%v / %m cases'); s.pb.hide(); s.statusBar().addPermanentWidget(s.pb); s.tb.doubleClicked.connect(lambda _: s.view('trace.json'))
        s.menus()
        for tb in (s.tb, s.st.tb): QShortcut(QKeySequence.Copy, tb, activated=lambda tb=tb: copy_cells(tb), context=Qt.WidgetShortcut)
        s.refresh(); selectable(s)

    def lazy_start(s):
        """preload every problem's results-db summaries in parallel threads (sqlite releases the GIL), then build the BF tabs
        one per event-loop turn as their data is ready: the window shows at once, the tabs appear as they load."""
        import problems, resultstab
        def pre(f, what):
            try:
                p = problems.load(f)
                if p.db and os.path.exists(p.db): (problems.breakdown_of if what == 'b' else resultstab.summary_of)(p.db, p.codes)
            except Exception: pass   # the tab reports read errors itself
        s.pool = ThreadPoolExecutor(8); fs = problems.problem_files()
        s.pre = {w: [s.pool.submit(pre, f, w) for f in fs] for w in 'bs'}
        s.todo = [('BF manage', 'b', lambda: ManageTab(s.log)), ('BF problems', 'b', lambda: ProblemTab(s.show_trace, s.log, s.bf_launch, s.add_state_test)),
                  ('BF results', 's', lambda: ResultsTab(s.show_trace, s.log, s.add_state_test, mkview)), ('BF extract', 'b', lambda: ExtractTab(s.show_trace, s.log, s.add_state_test)),
                  ('BF post analysis', 's', lambda: PostTab(s.show_trace, s.log, s.add_state_test, mkview))]
        s.lt = QTimer(s); s.lt.timeout.connect(s.lazy_step); s.lt.start(30)
    def lazy_step(s):
        if not s.todo: s.lt.stop(); s.pool.shutdown(wait=False); return
        name, need, make = s.todo[0]
        if not all(f.done() for f in s.pre[need]): return
        s.todo.pop(0); w = make(); ph = s.pages[name]; s.pages[name] = w
        attr = {'BF manage': 'bm', 'BF problems': 'bp', 'BF results': 'ph', 'BF extract': 'ex', 'BF post analysis': 'pp'}[name]; setattr(s, attr, w)
        i = s.tabs.indexOf(ph)
        if i >= 0:
            cur = s.tabs.currentIndex(); s.tabs.removeTab(i); s.tabs.insertTab(i, w, name); s.tabs.setCurrentIndex(cur)
        ph.deleteLater()
        selectable(w); import ui; ui.apply_tips(w)   # hover help on abbreviations / confusing terms of the brute-force tabs
        if name == 'BF problems': w.on_dirty = lambda d: s.tabs.setTabText(s.tabs.indexOf(w), 'BF problems *' if d else 'BF problems') if s.tabs.indexOf(w) >= 0 else None
        s.log(f'{name} ready')

    def menus(s):
        """menu bar (Alt+underlined letter opens a menu, then the underlined letter of an item); was the left button panel."""
        mb = s.menuBar()
        def act(m, t, c, key=None):
            a = QAction(t, s); a.triggered.connect(lambda _=False: c()); m.addAction(a)
            if key: a.setShortcut(QKeySequence(key))
            return a
        for g, items in (('&Add tests', (('&Add test...', s.add, 'Ctrl+N'), ('Add test &batch...', s.batch, None), ('&Sandbox...', s.sandbox, None))),
                         ('&Modify tests', (('&Edit test...', s.edit, 'F2'), ('&Remove', s.remove, 'Del'))),
                         ('&Run tests', (('Run &selected', lambda: s.bg(s.sel()), 'F5'), ('Run &all', lambda: s.bg(s.all()), 'Shift+F5'), ('&Trigger...', s.trig, None))),
                         ('&Viewers', (('View &start', lambda: s.view('start.litematic'), None), ('View &end', lambda: s.view('end.litematic'), None), ('View &trace', lambda: s.view('trace.json'), None)))):
            m = mb.addMenu(g)
            for t, c, k in items: act(m, t, c, k)
        m.addSeparator(); a = QAction('Te&xtured 3D', s, checkable=True); a.setChecked(use3d()); a.setEnabled(HAS3D); m.addAction(a)
        a.setToolTip('deepslate renderer (render3d/); off or unavailable = matplotlib' + ('' if HAS3D else '. Unavailable: run render3d/fetch_assets.py')); m.setToolTipsVisible(True)
        a.toggled.connect(lambda on: QSettings('um', 'testbench').setValue('tex3d', 'true' if on else 'false'))
        s.tm = mb.addMenu('&Tabs'); s.tm.aboutToShow.connect(s.fill_tabs); s.fill_tabs()
        m = mb.addMenu('&Others'); act(m, '&Export statistics...', s.export); m.addSeparator(); h = m.addMenu('&Help')
        act(h, '&Tabs', lambda: s.help('Tabs', '\n\n'.join('%s\n%s' % kv for kv in HELP_TABS.items()))); act(h, '&Using the GUI', lambda: s.help('Using the GUI', HELP_USE))

    def fill_tabs(s):
        """Close tab, then every tab: click = go to it (reopened if closed). Ctrl+W closes, Ctrl+(Shift+)Tab cycles."""
        m = s.tm; m.clear(); a = QAction('&Close tab', m); a.setShortcut(QKeySequence('Ctrl+W')); a.triggered.connect(lambda _=False: s.tabs.count() and s.tabs.removeTab(s.tabs.currentIndex())); m.addAction(a); m.addSeparator()
        for t in s.pages:
            a = QAction('&' + t, m, checkable=True); a.setChecked(s.tabs.indexOf(s.pages[t]) >= 0); a.triggered.connect(lambda _=False, t=t: s.tab(t)); m.addAction(a)

    def help(s, title, text):
        b = QMessageBox(s); b.setWindowTitle('Help: ' + title); b.setText(text); b.setTextInteractionFlags(Qt.TextSelectableByMouse); b.exec()

    def log(s, m, _ms=0): s.con.log(m)
    def closeEvent(s, e):
        if hasattr(s, 'bp') and not s.bp.ask_close(): return e.ignore()   # unsaved problem edits: Save / Discard / Cancel
        if hasattr(s, 'bm') and s.bm.running():
            if QMessageBox.question(s, 'Close', 'A brute-force search runs from the BF manage tab.\nStop it (Ctrl-C: it saves and pauses, Start resumes it) and close?') != QMessageBox.Yes: return e.ignore()
            s.bm.shutdown()
        s.wt.shutdown(); super().closeEvent(e)
    def tab(s, t):
        """show (reopen if closed) tab t"""
        w = s.pages[t]; i = s.tabs.indexOf(w)
        if i < 0: i = s.tabs.addTab(w, t)
        s.tabs.setCurrentIndex(i)
    def eventFilter(s, o, e):
        if o is s.tabs.tabBar() and e.type() == QEvent.MouseButtonRelease and e.button() == Qt.MiddleButton:
            i = o.tabAt(e.position().toPoint())
            if i >= 0: s.tabs.removeTab(i); return True
        return super().eventFilter(o, e)
    def names(s): return sorted(n for n in os.listdir(CASES) if not n.startswith('.') and os.path.isdir(P(n, ''))) if os.path.isdir(CASES) else []
    def all(s): return [s.tb.item(i, 0).text() for i in range(s.tb.rowCount())]
    def sel(s): return [s.tb.item(i.row(), 0).text() for i in s.tb.selectionModel().selectedRows()]
    def mt(s, n, f='result.json'):
        try: return os.path.getmtime(P(n, f))
        except OSError: return 0
    def poll(s):  # live refresh when any result.json / stats.json changes
        cur = {n: (s.mt(n), s.mt(n, 'stats.json')) for n in s.names()}
        if cur != s.stamp: s.refresh()

    def refresh(s):
        keep = s.sel(); names = s.names(); s.stamp = {n: (s.mt(n), s.mt(n, 'stats.json')) for n in names}; s.st.load(names)
        s.tb.setSortingEnabled(False); s.tb.clearSelection(); s.tb.setRowCount(len(names))
        for i, n in enumerate(names):
            r = result(n); v = r.get('verdict', '')
            for j, t in enumerate((n, v or '-', r.get('trigger') or '', str(r.get('match_ticks', ''))[:50], r.get('timestamp', ''), details(n).replace('\n', ' ')[:100])):
                it = Item(t)
                if v in COL: it.setBackground(QColor(COL[v])); it.setForeground(QColor('black'))
                s.tb.setItem(i, j, it)
            s.tb.item(i, 5).setToolTip(details(n))
        s.tb.setSortingEnabled(True)
        for i in range(s.tb.rowCount()):
            if s.tb.item(i, 0).text() in keep: s.tb.selectRow(i)
        s.detail()

    def detail(s):
        sel = s.sel()
        if not sel: s.txt.setPlainText(''); return
        n = sel[0]; r = result(n); o = ['%s: %s  trigger=%s  ticks=%s' % (n, r.get('verdict'), r.get('trigger'), r.get('match_ticks'))] + (['details: ' + details(n)] if details(n) else [])
        for x in r.get('runs', []):
            o.append('%s %-22s matched=%s best_tick=%s diff=%s%s' % ('*' if x['match_ticks'] else ' ', x['label'], x['match_ticks'], x['best_tick'], x['score'], ' oos=' + x['oos'] if x['oos'] else ''))
        o.append(r.get('message', ''))
        try: o += ['--- trace.txt tail ---'] + open(P(n, 'trace.txt')).read().splitlines()[-25:]
        except OSError: pass
        s.txt.setPlainText('\n'.join(o))

    def bg(s, names):
        if not names or (s.wk and s.wk.isRunning()): return
        s.left = s.total = len(names); s.ran = list(names); s.t0 = time.time(); s.wk = Worker(names)
        s.wk.done.connect(s.on_done); s.wk.fail.connect(lambda e: (s.pb.hide(), QMessageBox.critical(s, 'Build', e))); s.wk.finished.connect(s.on_finished)   # table: poll() picks up the new files
        s.pb.setRange(0, s.total); s.pb.setValue(0); s.pb.show(); s.log('running %d case(s), up to %d at once' % (s.total, min(PAR, s.total))); s.wk.start()
    def on_done(s, n):
        s.left -= 1; s.pb.setValue(s.total - s.left); r = result(n); s.log('done: %s -> %s (%d left)%s' % (n, r.get('verdict') or '?', s.left, ' ' + r['message'][:90] if r.get('message') and r.get('verdict') != 'valid' else ''))
    def on_finished(s):
        s.poll(); s.pb.hide(); v = {}
        for n in s.ran: k = result(n).get('verdict') or 'no result'; v[k] = v.get(k, 0) + 1
        s.log('run finished: %d case(s) in %.1f s (%s)' % (s.total, time.time() - s.t0, ', '.join('%d %s' % (c, k) for k, c in sorted(v.items()))))

    def add(s):
        d = Add(s)
        if not d.exec(): return
        n = d.name.text().strip(); a, b = d.f['start'].text(), d.f['end'].text().strip() or None
        try:
            if not n or os.path.exists(P(n, '')): raise ValueError('name empty or exists')
            mkcase(n, a, b, d.mx.value(), text=d.det.toPlainText())
        except Exception as e: QMessageBox.critical(s, 'Add test', str(e)); return
        s.refresh(); s.log('added case %s%s' % (n, '' if b else ' (no end schematic: period finder)'))
        if d.run: s.bg([n])

    def edit(s):
        """Edit = the Add window prefilled; on accept the old case is replaced by the new one (other scenario fields kept)."""
        sel = s.sel()
        if not sel: return QMessageBox.information(s, 'Edit test', 'Select a case first')
        o = sel[0]; d = Add(s, o)
        if not d.exec(): return
        n = d.name.text().strip(); tmp = P('.edit_tmp', '')
        try:
            if not n or (n != o and os.path.exists(P(n, ''))): raise ValueError('name empty or exists')
            shutil.rmtree(tmp, ignore_errors=True); os.makedirs(tmp)
            a, b = (shutil.copy(d.f[k].text(), os.path.join(tmp, k + '.litematic')) if d.f[k].text().strip() else None for k in ('start', 'end'))   # copy first: sources may be in the old folder
            sc = scenario(o); shutil.rmtree(P(o, '')); mkcase(n, a, b, d.mx.value(), sc, d.det.toPlainText()); shutil.rmtree(tmp)
        except Exception as e: QMessageBox.critical(s, 'Edit test', str(e)); return
        s.refresh(); s.log('saved case %s' % n)
        if d.run: s.bg([n])

    def batch(s):
        fs = QFileDialog.getOpenFileNames(s, 'Add test batch: <n>s / <n>e .litematic', lastdir(), 'Litematic (*.litematic)')[0]
        if not fs: return
        setdir(fs[0]); d = Batch(s, fs)
        if not d.pairs or not d.exec(): return
        new, skip = [], []
        for n, (a, b) in d.pairs.items():
            nm = d.pre.text() + str(n)
            if os.path.exists(P(nm, '')): skip.append(nm)
            else: mkcase(nm, a, b, d.mx.value()); new.append(nm)
        s.refresh(); s.log('created %d, skipped existing: %s' % (len(new), ', '.join(skip) or '-'))
        if d.run.isChecked(): s.bg(new)

    def remove(s):
        for n in s.sel():
            if QMessageBox.question(s, 'Remove', 'Delete case "%s" and its folder?' % n) == QMessageBox.Yes: shutil.rmtree(P(n, '')); s.log('removed ' + n)
        s.refresh()

    def trig(s):
        sel = s.sel()
        if not sel: return QMessageBox.information(s, 'Trigger', 'Select a case first')
        d = Trig(s, sel[0])
        if d.exec(): d.save(sel[0]); s.bg([sel[0]])

    def export(s):
        """CSV of stats.json rows (selected cases, or all)."""
        p = QFileDialog.getSaveFileName(s, 'Export statistics (selected or all)', os.path.join(lastdir() or HERE, 'um_stats.csv'), 'CSV (*.csv)')[0]
        if not p: return
        rows = [r for r in (stats(n) for n in s.sel() or s.all()) if r]; keys = list(dict.fromkeys(k for r in rows for k in r))
        with open(p, 'w', newline='') as fh: w = csv.DictWriter(fh, keys); w.writeheader(); w.writerows(rows)
        s.log('exported %d rows to %s' % (len(rows), p))

    def add_state_test(s, name, blocks, origin, mx, text, trig=None):
        """brute-force state -> test case: blocks [(x,y,z,name,props)] relative to `origin` (world coords), trig = scenario trigger relative to it
        (default: 1 gt redstone pulse under the origin; problems.scenario_trigger), no end (period finder). False if the case exists."""
        if os.path.exists(P(name, '')): return False
        import tempfile
        tmp = os.path.join(tempfile.mkdtemp(), 's.litematic'); litematic.write(tmp, blocks)
        mkcase(name, tmp, None, mx, {'triggers': [trig or {'x': 0, 'y': -1, 'z': 0, 'kind': 'pulse'}], 'auto_observers': False, 'origin': list(origin), 'notes': ''}, text)
        s.refresh(); s.log('added test ' + name); return True

    def bf_launch(s, path, run):
        """BF problems > Launch run: open the problem in BF manage with --start-run = run (the user still presses Start)."""
        s.tab('BF manage'); bm = s.bm; i = bm.pc.findData(path)
        if i < 0: bm.pc.addItem(path, path); i = bm.pc.count() - 1
        import problems as P
        try: drv = 'script' if P.run_driver(P.load(path), run) == 'pinhole' else 'bfdriver'   # the run's engine says which program runs it
        except Exception: drv = None
        bm.pc.setCurrentIndex(i); bm.load(path, drv)
        if '--start-run' in bm.opts: bm.opts['--start-run'][1].setValue(run)
        bm.apply_run(run)   # options with a run field (e.g. --tmax <- win.tmax)
        s.log('BF problems: run %s ready in BF manage (press Start)' % run)

    def show_trace(s, path):
        w = mkview(path); s.views.append(w); w.show(); return w

    def view(s, f):
        sel = s.sel()
        if not sel: return QMessageBox.information(s, 'View', 'Select a case first')
        if not os.path.exists(P(sel[0], f)): return QMessageBox.information(s, 'View', f + ' not found (run the case first)')
        hl = None; t = result(sel[0]).get('trigger') or ''
        m = re.search(r'(?:observer|fire|update|poke) (-?\d+) (-?\d+) (-?\d+)', t)
        if m and f != 'end.litematic': hl = [int(x) for x in m.groups()]
        w = mkview(P(sel[0], f), hl, P(sel[0], 'end.litematic') if f == 'trace.json' else None); s.views.append(w); w.show()
        if hasattr(w, 'triggerRequested'): w.triggerRequested.connect(lambda x, y, z, k, n=sel[0], lean=f == 'trace.json': s.set_trigger(n, (x, y, z), k, lean))

    def set_trigger(s, n, p, kind, lean):
        """trigger chosen in a 3D view (Lean coords for traces, schematic coords for start.litematic) -> scenario.json, rerun."""
        sc = scenario(n); sh = run_case.shift(sc, litematic.read(P(n, 'start.litematic'))) if lean else (0, 0, 0)
        x, y, z = (p[i] - sh[i] for i in range(3))
        if QMessageBox.question(s, 'Trigger', 'Case %s: replace the triggers by %s at %d %d %d (start-schematic coordinates) and rerun?' % (n, kind, x, y, z)) != QMessageBox.Yes: return
        sc['triggers'] = [{'x': x, 'y': y, 'z': z, 'kind': kind} if kind in ('fire', 'update') else {'x': x, 'y': y, 'z': z, 'block': kind}]
        sc['auto_observers'] = False; json.dump(sc, open(P(n, 'scenario.json'), 'w'), indent=1); s.bg([n])

    def sandbox(s):
        if not HAS3D: return QMessageBox.information(s, 'Sandbox', 'needs the textured 3D viewer (render3d/fetch_assets.py)')
        from render3d import sandbox
        w = sandbox.Sandbox(); s.views.append(w); w.show()

if __name__ == '__main__':
    a = QApplication(sys.argv); w = Win(); w.show(); sys.exit(a.exec())
