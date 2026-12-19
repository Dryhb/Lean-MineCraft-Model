#!/usr/bin/env python3
"""view3d.py <start.litematic|trace.json> [x y z]: textured 3D viewer (QWebEngine + deepslate, page.html).
API: available() -> bool; Viewer3D(path, hl=None, target=None) -> QMainWindow,
  signals blockClicked(x,y,z,state), triggerRequested(x,y,z,kind) (kind: fire | update | redstone_block).
Tick stepping and action stepping: every entry of the per-tick ghost log (trace.json `log`: writes, scheduled ticks,
block events, in execution order, with phase markers) is one action; the world after k actions of tick t is the world of
tick t with the later writes of that tick undone.
Controls: left drag orbit, right drag pan, wheel zoom; left click = select (left panel), right click = menu."""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); VENDOR = os.path.join(HERE, 'vendor')
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'tools'))

def available():
    """True if QtWebEngine+QtWebChannel import and the vendored assets exist (else caller should use the matplotlib viewer)."""
    try:
        import PySide6.QtWebEngineWidgets, PySide6.QtWebChannel  # noqa
    except Exception:
        return False
    return all(os.path.exists(os.path.join(VENDOR, f)) for f in ('assets.js', 'deepslate.umd.cjs', 'gl-matrix-min.js'))

from PySide6.QtCore import Qt, QTimer, QUrl, QObject, Signal, Slot, QPoint
from PySide6.QtGui import QCursor, QPainter, QColor, QPen, QKeySequence, QShortcut, QGuiApplication, QPolygonF
from PySide6.QtWidgets import (QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QLabel, QListWidget,
    QListWidgetItem, QMenu, QSplitter, QCheckBox, QToolButton, QDoubleSpinBox, QSpinBox)

def stname(st): return st.split('[', 1)[0]
DV = {'east': (1, 0, 0), 'west': (-1, 0, 0), 'up': (0, 1, 0), 'down': (0, -1, 0), 'south': (0, 0, 1), 'north': (0, 0, -1)}
DIRS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

def load(path):
    """-> (frames [{'t','label','blocks':[[x,y,z,state]],'log':[...]}], title)."""
    if path.endswith('.json'):
        t = json.load(open(path))
        return [{'t': f['t'], 'label': 'OOS: ' + f['oos'] if f['oos'] else '', 'blocks': f['blocks'], 'log': f.get('log', [])} for f in t['ticks']], 'trace ' + t['run']
    import litematic
    bl = [[x, y, z, n + ('[' + ','.join('%s=%s' % kv for kv in sorted(p.items())) + ']' if p else '')] for x, y, z, n, p in litematic.read(path)]
    return [{'t': 0, 'label': '', 'blocks': bl, 'log': []}], os.path.basename(path)

def describe(e):
    k = e[0]; p = '(%d,%d,%d)' % tuple(e[1:4]) if k in 'wse' else ''
    if k == 'w': return 'write %s %s -> %s [%s]' % (p, e[4], e[5], e[6])
    if k == 's': return 'schedule %s tick %s at gt %s prio %s%s' % (p, e[4], e[5], e[6], '' if e[7] else ' (duplicate, dropped)')
    if k == 'e': return 'block event %s %s b0=%s b1=%s%s' % (p, e[4], e[5], e[6], '' if e[7] else ' (duplicate, dropped)')
    if k == 'be': return 'moving block #%s at (%d,%d,%d): %s, dir %s%s%s' % (e[1], *e[2:5], e[5], e[6], ', extending' if e[7] else ', retracting', ', source' if e[8] else '') if len(e) > 5 else 'new block entity #%s' % e[1]
    return 'phase: ' + e[1]

class Scene:
    """Frames of a trace; positions (t, k) = world of tick t after its first k log entries."""
    def __init__(s, frames):
        s.F = frames; s.W = [{tuple(b[:3]): b[3] for b in f['blocks']} for f in frames]; s.n = len(frames); s._pos = None
    def log(s, t): return s.F[t]['log']
    def full(s, t): return len(s.log(t))
    def world(s, t, k=None):
        L = s.log(t)
        if k is None or k >= len(L): return s.W[t]
        w = dict(s.W[t])
        for e in reversed(L[k:]):
            if e[0] == 'w':
                p = tuple(e[1:4])
                if stname(e[4]) == 'air': w.pop(p, None)
                else: w[p] = e[4]
        return w
    def positions(s):
        """action-step sequence: (t, 0) then (t, i+1) after each non-phase entry i (computed once)."""
        if s._pos is not None: return s._pos
        o = []
        for t in range(s.n):
            o.append((t, 0)); o += [(t, i + 1) for i, e in enumerate(s.log(t)) if e[0] != 'phase']
        s._pos = o; return o
    def phase(s, t, k):
        ph = ''
        for e in s.log(t)[:k]:
            if e[0] == 'phase': ph = e[1]
        return ph
    def track(s, t0, p0, name=None):
        """position of the block at p0 (tick t0) in every tick. `name` = its block type as displayed (default: at the end of t0);
        a moving_piston cell holds the block its moving-block entity carries. Moves are read from the moving-block entities
        ("be" log entries: destination q, direction, extending): the block came from q - (dir if extending else -dir)."""
        mv, cum = [], {}
        for t in range(s.n):
            for e in s.log(t):
                if e[0] == 'be' and len(e) > 5: cum[tuple(e[2:5])] = stname(e[5])
            mv.append(dict(cum))
        name = name or stname(s.W[t0].get(p0, 'air'))
        if name == 'moving_piston': name = mv[t0].get(p0, name)
        holds = lambda t, p: stname(s.W[t].get(p, 'air')) == name or (stname(s.W[t].get(p, 'air')) == 'moving_piston' and mv[t].get(p) == name)
        src = lambda e: tuple(q - (1 if e[7] else -1) * d for q, d in zip(e[2:5], DV[e[6]]))
        bes = lambda ts: [e for t in ts if 0 <= t < s.n for e in s.log(t) if e[0] == 'be' and len(e) > 5 and stname(e[5]) == name]
        path = {t0: p0}; p = p0
        for t in range(t0 + 1, s.n):
            if not holds(t, p):
                c = [tuple(e[2:5]) for e in bes((t - 1, t)) if src(e) == p]
                if c: p = c[-1]
            path[t] = p
        p = p0
        for t in range(t0, 0, -1):
            if not holds(t - 1, p):
                c = [src(e) for e in bes((t, t - 1)) if tuple(e[2:5]) == p]
                if c: p = c[0]
            path[t - 1] = p
        return path
    def changes(s, path):
        """[(t, i, entry)] log entries touching the (tracked) position of each tick."""
        return [(t, i, e) for t in range(s.n) for i, e in enumerate(s.log(t)) if e[0] in 'wse' and tuple(e[1:4]) == path.get(t)]
    def box(s, t, r=2):
        """bbox (lo, hi inclusive) of all blocks in ticks t-r..t+r (5-tick window: no jumps when moving blocks vanish)."""
        ps = [p for u in range(max(0, t - r), min(s.n, t + r + 1)) for p in s.W[u]]
        if not ps: return (0, 0, 0), (0, 0, 0)
        return tuple(min(p[i] for p in ps) for i in range(3)), tuple(max(p[i] for p in ps) for i in range(3))

def normalize(w):
    if not w: return set(), (0, 0, 0)
    lo = tuple(min(p[i] for p in w) for i in range(3)); return {(p[0] - lo[0], p[1] - lo[1], p[2] - lo[2], st) for p, st in w.items()}, lo

class Timeline(QWidget):
    """tick bar: click/drag to seek; keys {'start': t, 'end': t} drawn as diamonds (sandbox)."""
    seek = Signal(int)
    def __init__(s):
        super().__init__(); s.n = 1; s.cur = 0; s.keys = {}; s.setMinimumHeight(30)
    def set(s, n, cur, keys=None):
        s.n, s.cur = max(1, n), cur; s.keys = keys if keys is not None else s.keys; s.update()
    def x(s, t): return 8 + (s.width() - 16) * t / max(1, s.n - 1)
    def mousePressEvent(s, e): s._go(e)
    def mouseMoveEvent(s, e): s._go(e)
    def _go(s, e): s.seek.emit(max(0, min(s.n - 1, round((e.position().x() - 8) / max(1, s.width() - 16) * (s.n - 1)))))
    def paintEvent(s, _):
        p = QPainter(s); p.setRenderHint(QPainter.Antialiasing); h = s.height(); pal = s.palette()
        p.fillRect(s.rect(), pal.base()); p.setPen(QPen(pal.text().color(), 1)); p.drawLine(8, h - 10, s.width() - 8, h - 10)
        step = next(d for d in (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 5000) if (s.width() - 16) / max(1, s.n - 1) * d >= 28)
        for t in range(0, s.n, step):
            x = s.x(t); p.drawLine(int(x), h - 14, int(x), h - 6); p.drawText(int(x) + 2, h - 14, str(t))
        for k, t in s.keys.items():
            if t is None: continue
            x = s.x(t); c = QColor('#2a9d3a' if k == 'start' else '#d03030'); p.setBrush(c); p.setPen(QPen(Qt.black, 1))
            p.drawPolygon(QPolygonF([QPoint(int(x), h - 18), QPoint(int(x) + 6, h - 10), QPoint(int(x), h - 2), QPoint(int(x) - 6, h - 10)]))
            p.drawText(int(x) + 7, h - 1, k)
        x = s.x(s.cur); p.setPen(QPen(QColor('#3080ff'), 3)); p.drawLine(int(x), 2, int(x), h - 2)

class _Bridge(QObject):
    click = Signal(int, str, int); ready = Signal(); wheeled = Signal(int); pan = Signal()
    @Slot()
    def pageReady(self): self.ready.emit()
    @Slot(int, str, int, int, int)
    def clicked(self, b, h, _sx, _sy, mods): self.click.emit(b, h, mods)   # mods: 1 shift, 2 alt
    @Slot(int)
    def wheel(self, d): self.wheeled.emit(d)
    @Slot()
    def panned(self): self.pan.emit()

class Viewer3D(QMainWindow):
    blockClicked = Signal(int, int, int, str)
    triggerRequested = Signal(int, int, int, str)
    def __init__(s, path=None, hl=None, target=None, frames=None, title=''):
        super().__init__()
        from PySide6.QtWebEngineWidgets import QWebEngineView
        from PySide6.QtWebChannel import QWebChannel
        if path: frames, title = load(path)
        s.sc = Scene(frames or [{'t': 0, 'label': '', 'blocks': [], 'log': []}]); s.hl = tuple(hl) if hl else None
        s.target = None
        if target and os.path.exists(target):   # no end.litematic (case without a target end state): view the trace alone
            import litematic; s.target = normalize({(x, y, z): n + ('[' + ','.join('%s=%s' % kv for kv in sorted(p.items())) + ']' if p else '') for x, y, z, n, p in litematic.read(target)})[0]
        s.t, s.k = 0, None; s.sel = None; s.path = None; s.tracking = False; s._ready = False; s.first = True; s.overlay = True; s.cam = None
        s.setWindowTitle('UM 3D viewer - ' + title)
        s.web = QWebEngineView(); s.bridge = _Bridge(); s.chan = QWebChannel(); s.chan.registerObject('bridge', s.bridge)
        s.web.page().setWebChannel(s.chan); s.bridge.ready.connect(s._on_ready); s.bridge.click.connect(s.on_click)
        s.bridge.wheeled.connect(s.on_wheel); s.bridge.pan.connect(lambda: (s.follow.setChecked(False), setattr(s, 'tracking', False)))
        w = QWidget(); s.setCentralWidget(w); v = QVBoxLayout(w); v.setContentsMargins(2, 2, 2, 2)
        s.bar = QHBoxLayout(); v.addLayout(s.bar); s.navs = []   # navs: tick/action buttons (embed(controls='ticks'))
        for t, tip, c in (('|<', 'start (tick 0, before the trigger)', lambda: s.go(0, 0)), ('<< tick', 'previous tick (Left)', lambda: s.tick(-1)),
                          ('< action', 'previous action (Shift+Left)', lambda: s.action(-1)), ('action >', 'next action (Shift+Right)', lambda: s.action(1)),
                          ('tick >>', 'next tick (Right)', lambda: s.tick(1)), ('Play', 'play/pause ticks', s.play)):
            b = QPushButton(t); b.setToolTip(tip); b.clicked.connect(c); s.bar.addWidget(b); s.navs.append(b)
        s.tps = QDoubleSpinBox(); s.tps.setRange(0.1, 1000); s.tps.setDecimals(1); s.tps.setSuffix(' tps'); s.tps.setValue(4.0); s.tps.setToolTip('play speed: ticks per second (current default = old 250 ms timer)')
        s.tpsmax = QCheckBox('max'); s.tpsmax.setToolTip('play as fast as possible (timer interval 0)'); s.bar.addWidget(s.tps); s.bar.addWidget(s.tpsmax)
        s.lab = QLabel(); s.lab.setTextInteractionFlags(Qt.TextSelectableByMouse); s.bar.addWidget(s.lab, 1)
        s.trig = QCheckBox('trigger'); s.trig.setChecked(True); s.trig.setToolTip('outline the trigger block'); s.trig.toggled.connect(s.show_)
        s.cmp = QCheckBox('compare to end'); s.cmp.setEnabled(s.target is not None); s.cmp.toggled.connect(s.show_)
        s.follow = QToolButton(); s.follow.setText('Follow machine'); s.follow.setCheckable(True); s.follow.setChecked(s.sc.n > 1)
        s.follow.setToolTip('camera centre = centre of the bounding box of all blocks within ticks t-2..t+2'); s.follow.toggled.connect(lambda on: (on and setattr(s, 'tracking', False), s.show_()))
        s.fast = QCheckBox('fast mode'); s.fast.setToolTip('no textures: flat colour per block type, moving_piston (b36) transparent')
        s.fast.toggled.connect(lambda on: (s.js('setFast(%s)' % ('true' if on else 'false')), s.show_()))
        s.xyz = [QSpinBox() for _ in 'xyz']
        for b, n in zip(s.xyz, 'xyz'): b.setRange(-10**7, 10**7); b.setPrefix(n + ' '); b.setToolTip('world %s of the camera centre' % n)
        gb = QPushButton('Go'); gb.setToolTip('move camera centre to x y z (turns off Follow machine)'); gb.clicked.connect(s.goto)
        for x in (s.trig, s.cmp, s.follow, s.fast, *s.xyz, gb): s.bar.addWidget(x)
        s.tl = Timeline(); s.tl.seek.connect(lambda t: s.go(t, None)); v.addWidget(s.tl)
        s.side = QWidget(); sv = QVBoxLayout(s.side); s.side.setMinimumWidth(300)
        hd = QHBoxLayout(); hd.addWidget(QLabel('<b>Selected block</b>')); xb = QPushButton('x'); xb.setFixedWidth(24); xb.clicked.connect(s.unselect); hd.addWidget(xb); sv.addLayout(hd)
        s.info = QLabel(); s.info.setWordWrap(True); s.info.setTextInteractionFlags(Qt.TextSelectableByMouse); s.info.setAlignment(Qt.AlignTop); sv.addWidget(s.info)
        s.evb = QToolButton(); s.evb.setCheckable(True); s.evb.setChecked(True); s.evb.setToolButtonStyle(Qt.ToolButtonTextBesideIcon); s.evb.setArrowType(Qt.DownArrow)
        s.evb.toggled.connect(lambda on: (s.ev.setVisible(on), s.evb.setArrowType(Qt.DownArrow if on else Qt.RightArrow))); sv.addWidget(s.evb)
        s.ev = QListWidget(); s.ev.setWordWrap(True); s.ev.itemClicked.connect(lambda it: s.go(*it.data(Qt.UserRole))); sv.addWidget(s.ev, 1)
        s.split = QSplitter(); s.split.addWidget(s.side); s.split.addWidget(s.web); s.split.setStretchFactor(1, 1); s.side.hide(); v.addWidget(s.split, 1)
        s.bottom = QVBoxLayout(); v.addLayout(s.bottom)   # sandbox hotbar
        s.timer = QTimer(s); s.timer.timeout.connect(lambda: s.tick(1)); s.set_tps(); s.tps.valueChanged.connect(s.set_tps); s.tpsmax.toggled.connect(s.set_tps)
        for k, c in (('Left', lambda: s.tick(-1)), ('Right', lambda: s.tick(1)), ('Shift+Left', lambda: s.action(-1)), ('Shift+Right', lambda: s.action(1))):
            QShortcut(QKeySequence(k), s, activated=c)
        s.resize(1150, 800); s.web.load(QUrl.fromLocalFile(os.path.join(HERE, 'page.html')))

    def embed(s, controls='full', overlay=True):
        """use as a child widget of another window (slides presenter): its own key shortcuts off (the host handles keys).
        controls: 'none', 'ticks' (tick/action buttons, play, tick label, timeline) or 'full' (whole toolbar + timeline);
        overlay text only if `overlay`. Call after setParent(host); may be called again to change controls/overlay."""
        s.setWindowFlags(Qt.Widget)
        for sc in s.findChildren(QShortcut): sc.setEnabled(False)
        for i in range(s.bar.count()):
            w = s.bar.itemAt(i).widget()
            if w: w.setVisible(controls == 'full' or controls == 'ticks' and (w in s.navs or w is s.lab))
        s.tl.setVisible(controls != 'none'); s.overlay = overlay; s.show_()

    # ---- navigation
    def set_frames(s, frames):
        s.sc = Scene(frames); s.t, s.k = 0, None; s.unselect(); s.show_()
    def go(s, t, k):
        s.t = max(0, min(s.sc.n - 1, t)); s.k = None if k is None or k >= s.sc.full(s.t) else k; s.show_()
    def load_trace(s, path, hl=None):
        """show another trace in this window (slideshow): scene, time, selection and camera are reset like a new viewer."""
        frames, title = load(path)
        s.timer.stop(); s.sc = Scene(frames or [{'t': 0, 'label': '', 'blocks': [], 'log': []}]); s.hl = tuple(hl) if hl else None
        s.t, s.k = 0, None; s.sel = None; s.path = None; s.tracking = False; s.first = True; s.side.hide()
        s.setWindowTitle('UM 3D viewer - ' + title); s.follow.blockSignals(True); s.follow.setChecked(s.sc.n > 1); s.follow.blockSignals(False); s.show_()
    def tick(s, d):
        if s.sc.n > 1: s.go((s.t + d) % s.sc.n if s.timer.isActive() else s.t + d, None)
    def action(s, d):
        ps = s.sc.positions(); cur = (s.t, s.sc.full(s.t) if s.k is None else s.k)
        i = next((j for j, q in enumerate(ps) if q >= cur), len(ps) - 1)
        if ps[i] != cur and d < 0: i += 1
        s.go(*ps[max(0, min(len(ps) - 1, i + d))])
    def play(s): s.timer.stop() if s.timer.isActive() else s.timer.start()
    def set_tps(s, *_):
        """timer interval from the tps box (or 0 = as fast as possible); takes effect immediately while playing (Qt restarts the period)."""
        s.tps.setEnabled(not s.tpsmax.isChecked()); s.timer.setInterval(0 if s.tpsmax.isChecked() else int(round(1000 / s.tps.value())))
    def goto(s):
        """camera centre to the x y z entry (world coords, block centre); Follow machine and tracking off so it stays put."""
        s.follow.setChecked(False); s.tracking = False; s.js('setTarget(%s,false)' % json.dumps([b.value() + .5 for b in s.xyz]))
    def set_frame(s, i): s.go(i, None)
    def set_highlight(s, p): s.hl = tuple(p) if p else None; s.show_()

    def _on_ready(s): s._ready = True; s.js('setFast(%s)' % ('true' if s.fast.isChecked() else 'false')); s.show_(); s._apply_cam()
    def get_camera(s, cb):
        """cb({'target', 'rot', 'dist', 'follow'}) with the current camera (asynchronous: read from the page)."""
        def got(r):   # nested JS arrays do not cross runJavaScript: they come back as JSON text
            if r: t, rot, dist = json.loads(r); cb({'target': t, 'rot': rot, 'dist': dist, 'follow': s.follow.isChecked()})
        if s._ready: s.web.page().runJavaScript('JSON.stringify(getCamera())', 0, got)
    def set_camera(s, cam):
        """restore a get_camera() result (now, or once the page is ready); with follow on, the target keeps following the machine."""
        s.cam = cam; s.follow.setChecked(bool(cam.get('follow'))); s._apply_cam()
    def _apply_cam(s):
        if s.cam: s.js('setCamera(%s)' % json.dumps({'rot': s.cam['rot'], 'dist': s.cam['dist'], 'target': None if s.cam.get('follow') else s.cam['target']}))
    def js(s, code):
        if s._ready: s.web.page().runJavaScript(code)

    def world(s): return s.sc.world(s.t, s.k)
    def show_(s, *_):
        if not s._ready: return
        w = s.world(); lo, hi = s.sc.box(s.t)
        if w: lo = tuple(min(lo[i], min(p[i] for p in w)) for i in range(3)); hi = tuple(max(hi[i], max(p[i] for p in w)) for i in range(3))
        org = [lo[i] - 2 for i in range(3)]; size = [hi[i] - lo[i] + 5 for i in range(3)]
        s.js('setWorld(%s,%s,%s)' % (json.dumps([[*p, st] for p, st in w.items()]), json.dumps(org), json.dumps(size)))
        outl = []
        if s.trig.isChecked() and s.hl: outl.append(s.hl)
        sp = s.selpos()
        if sp: outl.append(sp)
        dl = ''
        if s.cmp.isChecked() and s.target is not None:
            cur, m = normalize(w); extra, miss = cur - s.target, s.target - cur
            outl += [(a + m[0], b + m[1], c + m[2]) for a, b, c, _ in extra | miss]; dl = '\ncompare to end: %d Lean-only, %d end-only (outlined)' % (len(extra), len(miss))
        s.js('setOutlines(%s)' % json.dumps([list(p) for p in outl]))
        if s.first or s.follow.isChecked() or s.tracking:
            c = sp if s.tracking and sp else tuple((lo[i] + hi[i] + 1) / 2 for i in range(3))
            if s.tracking and sp: c = tuple(x + .5 for x in sp)
            s.js('setTarget(%s,%s)' % (json.dumps(list(c)), 'true' if s.first else 'false'))
            if s.first: s.js('setDist(%f)' % (max(4, sum((hi[i] - lo[i] + 1) ** 2 for i in range(3)) ** .5 * .9 + 3)))
            s.first = False
        L = s.sc.log(s.t); k = s.sc.full(s.t) if s.k is None else s.k; acts = [i for i, e in enumerate(L) if e[0] != 'phase']
        j = sum(1 for i in acts if i < k); last = next((L[i] for i in range(k - 1, -1, -1) if L[i][0] != 'phase'), None)
        head = 'tick %d / %d%s   action %d / %d%s' % (s.sc.F[s.t]['t'], s.sc.n - 1, '  (%s)' % s.sc.F[s.t]['label'] if s.sc.F[s.t]['label'] else '', j, len(acts),
                                                  '   phase: ' + s.sc.phase(s.t, k) if s.sc.phase(s.t, k) else '')
        txt = head + ('\nlast: ' + describe(last) if last else '') + (('\ntrigger: %d %d %d' % s.hl) if s.hl and s.trig.isChecked() else '') + dl
        txt += ('\nselected: %d %d %d  %s' % (*sp, w.get(sp, 'air')) if sp else '') + ('   [tracking]' if s.tracking else '') + ('   [follow]' if s.follow.isChecked() else '')
        s.js('setText(%s)' % json.dumps(txt if s.overlay else '')); s.lab.setText(head); s.tl.set(s.sc.n, s.t); s.update_side()

    # ---- selection, side panel
    def selpos(s):
        if not s.sel: return None
        return s.path.get(s.t, s.sel[1]) if s.path else s.sel[1]
    def select(s, p):
        s.sel = (s.t, tuple(p)); s.path = s.sc.track(s.t, tuple(p), stname(s.world().get(tuple(p), 'air'))) if s.sc.n > 1 else {0: tuple(p)}; s.side.show(); s.fill_events(); s.show_()
    def unselect(s): s.sel = None; s.path = None; s.tracking = False; s.side.hide(); s.show_() if s._ready else None
    def fill_events(s):
        s.ev.clear(); s.chg = s.sc.changes(s.path or {})
        for t, i, e in s.chg:
            it = QListWidgetItem('t%-4d #%-3d %s\n      %s' % (s.sc.F[t]['t'], i, s.sc.phase(t, i) or '-', describe(e))); it.setData(Qt.UserRole, (t, i + 1)); s.ev.addItem(it)
        s.evb.setText('Block event timeline (%d entries, past and future)' % len(s.chg))
    def update_side(s):
        if not s.sel: return
        sp = s.selpos(); w = s.world(); cur = (s.t, s.sc.full(s.t) if s.k is None else s.k)
        s.info.setText('position %d %d %d (tick %d)\nstate %s%s' % (*sp, s.sc.F[s.t]['t'], w.get(sp, 'air'), '\ntracked from tick %d at %s' % (s.sel[0], s.sel[1]) if s.path and s.sc.n > 1 else ''))
        best = -1
        for r, (t, i, _) in enumerate(s.chg):
            done = (t, i + 1) <= cur; s.ev.item(r).setForeground(QColor('#888888') if not done else s.palette().text().color())
            if done: best = r
        if best >= 0: s.ev.setCurrentRow(best); s.ev.scrollToItem(s.ev.item(best))
        else: s.ev.clearSelection()

    # ---- mouse
    def on_click(s, b, h, mods):
        hit = json.loads(h) if h else None
        if b == 0:
            if hit and hit['hit']: s.select(hit['pos']); s.blockClicked.emit(*hit['pos'], hit['state'])
            else: s.blockClicked.emit(0, 0, 0, '')
        elif b == 2: s.menu(hit)
    def on_wheel(s, d): pass
    def change(s, d):
        if not s.sel: return
        cur = (s.t, s.sc.full(s.t) if s.k is None else s.k); ks = [(t, i + 1) for t, i, _ in s.chg]
        n = [q for q in ks if q > cur] if d > 0 else [q for q in ks if q < cur]
        if n: s.go(*(n[0] if d > 0 else n[-1]))
    def menu(s, hit):
        m = QMenu(s); p = tuple(hit['pos']) if hit and hit['hit'] else None
        if p:
            if s.sel is None or s.selpos() != p: s.select(p)
            st = hit['state']; m.addSection('%d %d %d  %s' % (*p, stname(st)))
            at0 = s.sc.world(0, 0).get(p) == st
            for kind, t in (('fire', 'Set as trigger: observer fires'), ('update', 'Set as trigger: block update to this block'), ('redstone_block', 'Set as trigger: place redstone block on this face')):
                if kind == 'fire' and stname(st) != 'observer': continue
                q = tuple(a + b for a, b in zip(p, hit['n'])) if kind == 'redstone_block' else p   # the redstone block goes on the clicked face
                a = m.addAction(t + ('' if at0 else '  (only at the start world)')); a.setEnabled(at0); a.triggered.connect(lambda _=0, k=kind, q=q: s.triggerRequested.emit(*q, k))
            m.addSeparator()
            m.addAction('Previous change of this block', lambda: s.change(-1)); m.addAction('Next change of this block', lambda: s.change(1))
            a = m.addAction('Track as centre (follow it across moves)'); a.setCheckable(True); a.setChecked(s.tracking)
            a.toggled.connect(lambda on: (setattr(s, 'tracking', on), on and s.follow.setChecked(False), s.show_()))
            m.addSeparator()
            m.addAction('Copy coordinates', lambda: QGuiApplication.clipboard().setText('%d %d %d' % p))
            m.addAction('Copy state', lambda: QGuiApplication.clipboard().setText(st))
        a = m.addAction('Compare to end target'); a.setCheckable(True); a.setChecked(s.cmp.isChecked()); a.setEnabled(s.target is not None); a.toggled.connect(s.cmp.setChecked)
        a = m.addAction('Follow machine'); a.setCheckable(True); a.setChecked(s.follow.isChecked()); a.toggled.connect(s.follow.setChecked)
        s.extend_menu(m, hit)
        m.exec(QCursor.pos())
    def extend_menu(s, m, hit): pass

def main():
    a = QApplication(sys.argv[:1]); args = [x for x in sys.argv[1:]]
    w = Viewer3D(args[0], [int(x) for x in args[1:4]] or None); w.blockClicked.connect(lambda *x: print('CLICK', x)); w.show(); sys.exit(a.exec())

if __name__ == '__main__': main()
