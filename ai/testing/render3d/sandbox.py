#!/usr/bin/env python3
"""Sandbox: build a machine, set triggers, simulate with the Lean engine, step ticks/actions, save as a test case.
Edit mode (like Minecraft): left click = break, right click = place on the clicked face (Alt+right = inverse facing), wheel = hotbar, middle drag = orbit,
Shift+middle drag = pan, Ctrl+wheel = zoom. Facing on placement follows the Java code: observer = looking direction,
piston = opposite of it, glazed terracotta = opposite horizontal direction.
Run mode: right click = trigger menu; Simulate runs umtest; timeline keys 'start' / 'end' choose the saved start/end states."""
import sys, os, json, base64, tempfile, subprocess, shutil
HERE = os.path.dirname(os.path.abspath(__file__)); TESTING = os.path.dirname(HERE)
sys.path.insert(0, HERE); sys.path.insert(0, TESTING); sys.path.insert(0, os.path.join(TESTING, 'tools'))
from PySide6.QtCore import Qt, QSize
from PySide6.QtGui import QImage, QPixmap, QIcon
from PySide6.QtWidgets import QApplication, QHBoxLayout, QToolButton, QPushButton, QSpinBox, QLabel, QInputDialog, QMessageBox, QFileDialog
import view3d, decode, litematic, run_case

HOTBAR = [('sandstone', 'block/sandstone'), ('glass', 'block/glass'), ('cyan_glazed_terracotta', 'block/cyan_glazed_terracotta'),
          ('redstone_block', 'block/redstone_block'), ('slime_block', 'block/slime_block'), ('honey_block', 'block/honey_block_side'),
          ('observer', 'block/observer_front'), ('note_block', 'block/note_block'), ('redstone_lamp', 'block/redstone_lamp'),
          ('piston', 'block/piston_side'), ('sticky_piston', 'block/piston_top_sticky')]
NAME = {v: k for k, v in view3d.DV.items()}

def icons():
    """hotbar icons cropped from the built atlas (vendor/assets.js)."""
    try:
        s = open(os.path.join(HERE, 'vendor', 'assets.js')).read(); a = json.loads(s[len('window.ASSETS='):-1])
        img = QImage.fromData(base64.b64decode(a['atlas'].split(',', 1)[1])); out = {}
        for n, t in HOTBAR:
            if t in a['uv']: u, v, w, h = a['uv'][t]; out[n] = QIcon(QPixmap.fromImage(img.copy(u, v, w, h).scaled(32, 32)))
        return out
    except Exception: return {}

def placed(name, look):
    """block state for placing `name` while looking along `look` (unit vector)."""
    i = max(range(3), key=lambda j: abs(look[j])); d = [0, 0, 0]; d[i] = 1 if look[i] > 0 else -1; d = tuple(d)
    op = tuple(-x for x in d)
    if name == 'observer': return 'observer[facing=%s,powered=false]' % NAME[d]
    if name in ('piston', 'sticky_piston'): return '%s[extended=false,facing=%s]' % (name, NAME[op])
    if name == 'cyan_glazed_terracotta':
        h = max((0, 2), key=lambda j: abs(look[j])); e = [0, 0, 0]; e[h] = -1 if look[h] > 0 else 1
        return 'cyan_glazed_terracotta[facing=%s]' % NAME[tuple(e)]
    if name == 'note_block': return 'note_block[instrument=harp,note=0,powered=false]'
    if name == 'redstone_lamp': return 'redstone_lamp[lit=false]'
    return name

def split(st):
    n, _, r = st.partition('['); return n, dict(kv.split('=') for kv in r.rstrip(']').split(',') if kv)

class Sandbox(view3d.Viewer3D):
    def __init__(s):
        s.edit = True; s.world0 = {(0, 0, 0): 'sandstone'}; s.trigs = []; s.keys = {'start': 0, 'end': None}   # sandstone: a first block to build on
        super().__init__(frames=[{'t': 0, 'label': '', 'blocks': [], 'log': []}], title='sandbox')
        s.setWindowTitle('UM sandbox'); s.follow.setChecked(False); s.cmp.hide(); s.triggerRequested.connect(s.add_trigger)
        r = QHBoxLayout(); s.bottom.addLayout(r); s.hb = []; ic = icons()
        for i, (n, _) in enumerate(HOTBAR):
            b = QToolButton(); b.setCheckable(True); b.setToolTip(n); b.setIconSize(QSize(32, 32)); b.setToolButtonStyle(Qt.ToolButtonTextUnderIcon)
            b.setText(n.replace('_block', '').replace('cyan_glazed_', '').replace('redstone_', 'rs ')[:10])
            if n in ic: b.setIcon(ic[n])
            b.clicked.connect(lambda _=0, i=i: s.pick(i)); r.addWidget(b); s.hb.append(b)
        r.addStretch(); s.cur = 0; s.pick(0)
        c = QHBoxLayout(); s.bottom.addLayout(c)
        s.modeb = QPushButton('Run mode'); s.modeb.clicked.connect(s.toggle); c.addWidget(s.modeb)
        s.ticks = QSpinBox(); s.ticks.setRange(1, 100000); s.ticks.setValue(60); s.ticks.setPrefix('ticks '); c.addWidget(s.ticks)
        for t, f in (('Simulate', s.simulate), ('Key start here', lambda: s.key('start')), ('Key end here', lambda: s.key('end')),
                     ('Save as test...', s.save), ('Open litematic...', s.open_lit), ('Clear', s.clear)):
            b = QPushButton(t); b.clicked.connect(f); c.addWidget(b)
        s.st = QLabel(); s.st.setTextInteractionFlags(Qt.TextSelectableByMouse); c.addWidget(s.st, 1); s.status()

    # ---- modes
    def _on_ready(s): s._ready = True; s.js("setMode('edit')"); s.js('setGround(0)'); s.js('setTarget([0.5,0.5,0.5],true)'); s.js('setDist(12)'); s.show_()
    def toggle(s):
        s.edit = not s.edit; s.modeb.setText('Edit mode' if not s.edit else 'Run mode')
        if not s.edit: s.set_frames([{'t': 0, 'label': 'not simulated yet', 'blocks': [[*p, st] for p, st in s.world0.items()], 'log': []}])
        s.js("setMode('%s')" % ('edit' if s.edit else 'view')); s.first = False; s.show_(); s.status()
    def world(s): return s.world0 if s.edit else s.sc.world(s.t, s.k)
    def status(s):
        s.st.setText('%s | %d blocks | triggers: %s | keys: start=%s end=%s' % ('EDIT: left break, right place, wheel hotbar, middle orbit' if s.edit else 'RUN: right click = trigger menu',
                     len(s.world0), '; '.join('%s %d %d %d' % (k, *p) for p, k in s.trigs) or 'none (all observers fire)', s.keys['start'], s.keys['end']))
        s.tl.set(s.sc.n, s.t, s.keys)
    def show_(s, *a):
        super().show_(*a)
        if s._ready and s.edit:
            s.js('setText(%s)' % json.dumps('EDIT  selected: %s   (right = place, Alt+right = inverse facing, left = break, wheel = hotbar, Ctrl+wheel = zoom, middle drag = orbit, Shift+middle = pan)' % HOTBAR[s.cur][0]))
        if hasattr(s, 'st'): s.tl.set(s.sc.n, s.t, s.keys)

    # ---- editing
    def pick(s, i):
        s.cur = i % len(HOTBAR)
        for j, b in enumerate(s.hb): b.setChecked(j == s.cur)
        s.show_()
    def on_wheel(s, d):
        if s.edit: s.pick(s.cur + d)
    def on_click(s, b, h, mods):
        if not s.edit: return super().on_click(b, h, mods)
        hit = json.loads(h) if h else None
        if not hit: return
        p = tuple(hit['pos'])
        if b == 0 and hit['hit']: s.world0.pop(p, None); s.trigs = [t for t in s.trigs if t[0] != p]
        elif b == 2:
            q = tuple(a + c for a, c in zip(p, hit['n']))
            look = hit.get('look') or hit['dir']
            if mods & 2: look = [-x for x in look]   # Alt+right click: inverse orientation
            if q not in s.world0: s.world0[q] = placed(HOTBAR[s.cur][0], look)
        else: return
        s.show_(); s.status()
    def extend_menu(s, m, hit):
        if s.edit or not hit or not hit['hit']: return
        m.addSeparator(); m.addAction('Clear triggers', lambda: (s.trigs.clear(), s.status()))
    def clear(s):
        if QMessageBox.question(s, 'Clear', 'Remove all blocks and triggers?') == QMessageBox.Yes:
            s.world0 = {(0, 0, 0): 'sandstone'}; s.trigs.clear(); s.edit = False; s.toggle()
    def open_lit(s):
        p = QFileDialog.getOpenFileName(s, 'Open litematic', '', 'Litematic (*.litematic)')[0]
        if not p: return
        s.world0 = {(x, y, z): n + ('[' + ','.join('%s=%s' % kv for kv in sorted(pr.items())) + ']' if pr else '') for x, y, z, n, pr in litematic.read(p)}
        s.trigs.clear(); s.first = True; s.edit = False; s.toggle()

    # ---- triggers + simulation
    def add_trigger(s, x, y, z, kind):
        s.trigs = [t for t in s.trigs if t[0] != (x, y, z)] + [((x, y, z), kind)]; s.status()
    def simulate(s):
        if not s.world0: return QMessageBox.information(s, 'Simulate', 'Place some blocks first')
        d = tempfile.mkdtemp(prefix='um_sandbox_')
        try:
            run_case.build(); L = lambda w: '\n'.join(decode.line(*p, *split(st)) for p, st in sorted(w.items())) + '\n'
            open(os.path.join(d, 'start.txt'), 'w').write(L(s.world0)); open(os.path.join(d, 'end.txt'), 'w').write(L(s.world0))
            tl = [decode.parse_trigger([*p, k]) for p, k in s.trigs] + (['noauto'] if s.trigs else [])
            open(os.path.join(d, 'trigger.txt'), 'w').write('\n'.join(tl) + '\n')
            r = subprocess.run([run_case.BIN] + [os.path.join(d, f) for f in ('start.txt', 'trigger.txt', 'end.txt')] + [str(s.ticks.value()), os.path.join(d, 'trace.json')],
                               capture_output=True, text=True, timeout=600)
            if r.returncode: raise RuntimeError(r.stdout[-1500:] + r.stderr[-1500:])
            fr, _ = view3d.load(os.path.join(d, 'trace.json'))
        except Exception as e: QMessageBox.critical(s, 'Simulate', str(e)); return
        finally: shutil.rmtree(d, ignore_errors=True)
        if s.edit: s.toggle()
        s.hl = s.trigs[0][0] if s.trigs else None; s.sc = view3d.Scene(fr); s.t, s.k = 0, 0; s.keys = {'start': 0, 'end': s.keys['end'] if s.keys['end'] is not None and s.keys['end'] < s.sc.n else None}
        s.show_(); s.status()
    def key(s, k):
        if s.edit: return QMessageBox.information(s, 'Key', 'Simulate first (run mode)')
        s.keys[k] = s.t; s.status()

    def save(s):
        if s.edit or s.sc.n < 2: return QMessageBox.information(s, 'Save', 'Simulate first, then set the end key')
        a, b = s.keys['start'], s.keys['end']
        if b is None or b <= a: return QMessageBox.information(s, 'Save', 'Set the end key after the start key')
        ws, we = s.sc.W[a], s.sc.W[b]
        warn = [w for w, c in (('the start key is not tick 0: pending ticks/events and moving blocks are not saved, triggers dropped', a > 0),
                               ('a key state contains moving_piston (unsupported in tests)', any('moving_piston' in st for st in list(ws.values()) + list(we.values())))) if c]
        if warn and QMessageBox.question(s, 'Save', 'Warning:\n- ' + '\n- '.join(warn) + '\n\nSave anyway?') != QMessageBox.Yes: return
        n, ok = QInputDialog.getText(s, 'Save as test', 'Case name:')
        n = n.strip()
        if not ok or not n: return
        d = os.path.join(TESTING, 'cases', n)
        if os.path.exists(d): return QMessageBox.critical(s, 'Save', 'case exists')
        os.makedirs(d); mn = tuple(min(p[i] for p in ws) for i in range(3))
        rel = lambda w, m: [(p[0] - m[0], p[1] - m[1], p[2] - m[2], *split(st)) for p, st in w.items()]
        litematic.write(os.path.join(d, 'start.litematic'), rel(ws, mn))
        litematic.write(os.path.join(d, 'end.litematic'), rel(we, tuple(min(p[i] for p in we) for i in range(3))))
        tr = [] if a > 0 else [dict(zip('xyz', (p[0] - mn[0], p[1] - mn[1], p[2] - mn[2])), **({'kind': k} if k in ('fire', 'update') else {'block': k})) for p, k in s.trigs]
        json.dump({'name': n, 'triggers': tr, 'auto_observers': not tr, 'max_ticks': b - a + 10, 'origin': list(mn),
                   'notes': 'sandbox: keys start=%d end=%d' % (a, b)}, open(os.path.join(d, 'scenario.json'), 'w'), indent=1)
        r = run_case.run(n)
        QMessageBox.information(s, 'Save', 'saved case "%s": %s %s' % (n, r['verdict'], r['match_ticks'][:10]))

def main():
    a = QApplication(sys.argv[:1]); w = Sandbox(); w.show(); sys.exit(a.exec())

if __name__ == '__main__': main()
