#!/usr/bin/env python3
"""viewer.py <start.litematic|end.litematic|trace.json> [x y z]: PySide6 + matplotlib 3D voxel viewer (tick slider for traces)."""
import sys, os, json, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'tools'))
import numpy as np, litematic
from PySide6.QtCore import Qt, QTimer
from PySide6.QtWidgets import QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QSlider, QLabel
import matplotlib; matplotlib.use('QtAgg')
from matplotlib.backends.backend_qtagg import FigureCanvasQTAgg as Canvas
from matplotlib.figure import Figure
from matplotlib.patches import Patch
from matplotlib.lines import Line2D

COL = {'sandstone': '#e6d9a0', 'glass': '#bfe6f5', 'redstone_block': '#d11a1a', 'slime_block': '#6cd95a', 'honey_block': '#f0a82a',
       'cyan_glazed_terracotta': '#1fa5a5', 'observer': '#6b6b6b', 'note_block': '#8a5a2b', 'redstone_lamp': '#c9a64a',
       'piston': '#b08a50', 'sticky_piston': '#7fbf5a', 'piston_head': '#d9c08a', 'moving_piston': '#ff00ff'}
D = {'east': (1, 0, 0), 'west': (-1, 0, 0), 'south': (0, 0, 1), 'north': (0, 0, -1), 'up': (0, 1, 0), 'down': (0, -1, 0)}
def parse(st):
    m = re.match(r'(\w+)(?:\[(.*)\])?', st); return m.group(1), dict(kv.split('=') for kv in (m.group(2) or '').split(',') if kv)
def style(st):
    """state -> (rgba face colour, legend label, marker or None); marker = (offset dir, fill colour, label)."""
    n, p = parse(st); on = lambda k: p.get(k) == 'true'; f = D.get(p.get('facing'))
    if n == 'redstone_lamp': return ('#ffee33', 'lamp lit', None) if on('lit') else ((.29, .23, .1, .45), 'lamp unlit', None)
    if n in ('piston', 'sticky_piston'):
        c = COL[n]; ex = on('extended'); mk = (f, '#202020', 'face covered by head') if ex else (f, 'white', 'piston head side')
        return ('#8a5a2b' if n == 'piston' else '#3f7f2a') if ex else c, n + (' (extended)' if ex else ''), mk
    if n == 'piston_head': return ('#a8e08a' if p.get('type') == 'sticky' else '#d9c08a'), 'head (%s%s)' % (p.get('type', ''), ', short' if on('short') else ''), None
    if n == 'moving_piston': return (1, 0, 1, .55), 'moving_piston', None
    if n == 'observer':
        o = on('powered'); b = tuple(-x for x in f) if f else None
        return ('#c04040' if o else COL[n]), 'observer powered' if o else 'observer', (b, '#ff3030' if o else '#3060ff', 'observer output (back, on)' if o else 'observer output (back)')
    return COL.get(n) or '#%06x' % (hash(n) & 0xFFFFFF), n, None

def load(path):
    """-> (frames [(label, [(x,y,z,state)])], title)"""
    if path.endswith('.json'):
        t = json.load(open(path))
        return [('tick %d%s' % (f['t'], ' OOS: ' + f['oos'] if f['oos'] else ''), [tuple(b) for b in f['blocks']]) for f in t['ticks']], 'trace ' + t['run']
    return [('', [(x, y, z, n + ('[' + ','.join('%s=%s' % kv for kv in sorted(p.items())) + ']' if p else '')) for x, y, z, n, p in litematic.read(path)])], os.path.basename(path)

class Viewer(QMainWindow):
    def __init__(s, path, hl=None):
        super().__init__(); s.frames, title = load(path); s.hl = tuple(hl) if hl else None; s.setWindowTitle('UM viewer - ' + title)
        s.fig = Figure(figsize=(7, 6)); s.cv = Canvas(s.fig); s.ax = s.fig.add_subplot(projection='3d')
        allb = [b for _, f in s.frames for b in f]
        s.lo = np.array([min(b[i] for b in allb) for i in range(3)]) if allb else np.zeros(3, int)
        s.hi = np.array([max(b[i] for b in allb) for i in range(3)]) + 1 if allb else np.ones(3, int)
        w = QWidget(); s.setCentralWidget(w); v = QVBoxLayout(w); v.addWidget(s.cv)
        r = QHBoxLayout(); v.addLayout(r)
        s.sl = QSlider(Qt.Horizontal); s.sl.setRange(0, len(s.frames) - 1); s.sl.valueChanged.connect(s.draw)
        s.lab = QLabel(); s.timer = QTimer(s); s.timer.timeout.connect(s.step)
        for t, c in (('<', lambda: s.step(-1)), ('>', lambda: s.step(1)), ('Play/Pause', s.play)):
            b = QPushButton(t); b.clicked.connect(c); r.addWidget(b)
        r.addWidget(s.sl, 1); r.addWidget(s.lab)
        if len(s.frames) < 2:
            for i in range(r.count()): r.itemAt(i).widget().hide()
        s.resize(900, 750); s.draw(0)

    def play(s): s.timer.stop() if s.timer.isActive() else s.timer.start(300)
    def step(s, d=1): s.sl.setValue((s.sl.value() + d) % len(s.frames))

    def draw(s, i):
        lab, bl = s.frames[i]; s.lab.setText('%s (%d/%d)' % (lab, i, len(s.frames) - 1)); ax = s.ax; ax.clear()
        # mc (x,y,z) -> plot (x,z,y): y is up
        ext = s.hi - s.lo; leg = {}; mk = {}
        if bl:
            lo = np.array([min(b[k] for b in bl) for k in range(3)]); hi = np.array([max(b[k] for b in bl) for k in range(3)]) + 1; n = hi - lo
            fill = np.zeros((n[0], n[2], n[1]), bool); fc = np.empty(fill.shape, dtype=object); ec = np.empty(fill.shape, dtype=object)
            for x, y, z, st in bl:
                c, lb, m = style(st); leg[lb] = c; k = (x - lo[0], z - lo[2], y - lo[1])
                fill[k] = True; fc[k] = c; ec[k] = '#ff9900' if s.hl == (x, y, z) else '#222222'
            g = np.indices((n[0] + 1, n[2] + 1, n[1] + 1)); X, Y, Z = g[0] + lo[0], g[1] + lo[2], g[2] + lo[1]
            ax.voxels(X, Y, Z, fill, facecolors=fc, edgecolors=ec, linewidth=0.4)
            for x, y, z, st in bl:
                m = style(st)[2]
                if m and m[0]: mk.setdefault(m[1:], []).append((x + .5 + .56 * m[0][0], z + .5 + .56 * m[0][2], y + .5 + .56 * m[0][1]))
        ax.set_xlim(s.lo[0], s.hi[0]); ax.set_ylim(s.lo[2], s.hi[2]); ax.set_zlim(s.lo[1], s.hi[1])
        ax.set_box_aspect((ext[0], ext[2], ext[1])); ax.set_xlabel('x'); ax.set_ylabel('z'); ax.set_zlabel('y')
        hs = [Patch(fc='none', ec='#ff9900', label='fired observer')] if s.hl else []
        hs += [Patch(fc=c, ec='#222', label=l) for l, c in sorted(leg.items())]
        for (c, l), pts in mk.items():
            q = np.array(pts); ax.scatter(q[:, 0], q[:, 1], q[:, 2], s=70, c=c, edgecolors='black', linewidths=1, depthshade=False, zorder=10)
            hs.append(Line2D([], [], marker='o', ls='', mfc=c, mec='black', label=l))
        ax.legend(handles=hs, loc='upper left', fontsize=7)
        s.cv.draw_idle()

if __name__ == '__main__':
    a = QApplication(sys.argv[:1]); w = Viewer(sys.argv[1], [int(x) for x in sys.argv[2:5]] or None); w.show(); sys.exit(a.exec())
