#!/usr/bin/env python3
"""Offscreen GUI test of the Watcher tab: QT_QPA_PLATFORM=offscreen QTWEBENGINE_CHROMIUM_FLAGS="--no-sandbox --use-gl=angle --use-angle=swiftshader --enable-unsafe-swiftshader --ignore-gpu-blocklist" \
testing/.venv/bin/python testing/test_watcher_gui.py <scratch folder>"""
import os, sys, shutil, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from PySide6.QtWidgets import QApplication
from PySide6.QtCore import QSettings
import gui

def wait(app, cond, t):
    t0 = time.time()
    while time.time() - t0 < t and not cond(): app.processEvents(); time.sleep(0.02)
    return cond()

def main():
    d = sys.argv[1]; os.makedirs(d, exist_ok=True); app = QApplication([]); QSettings('um', 'testbench').remove('watch_dir')
    w = gui.Win(); w.show(); t = w.wt; w.tab('Watcher'); assert w.tabs.currentWidget() is t
    t.dir.setText(d); t.re.setText(r'.*s\.litematic$'); t.go.setChecked(True)
    print('started:', t.msg.text())
    shutil.copy(os.path.join(HERE, 'cases/10gt_e/start.litematic'), os.path.join(d, 'm10s.litematic')); shutil.copy(os.path.join(HERE, 'cases/17/start.litematic'), os.path.join(d, 'ignore.litematic'))
    ok = wait(app, lambda: t.tb.rowCount() == 1 and t.tb.item(0, 2).text().startswith(('done', 'error', 'waiting')), 30)
    row = [t.tb.item(0, j).text() for j in range(5)]; print('row:', row)
    assert ok and row[2].startswith('done') and 'flying' in row[4], row
    v = t.viewer; assert v is not None and v.isVisible(); wait(app, lambda: v._ready, 20)
    print('viewer: frames', v.sc.n, 'playing', v.timer.isActive()); assert v.timer.isActive() and v.sc.n == 101
    t0 = v.t; wait(app, lambda: v.t != t0, 3); print('tick advanced', t0, '->', v.t); assert v.t != t0
    # waiting for trigger: a world with no candidates, then a manual trigger via the viewer signal
    from tools import litematic as L
    L.write(os.path.join(d, 'x1s.litematic'), [(0, 0, 0, 'sandstone', {}), (1, 0, 0, 'observer', {'facing': 'east', 'powered': 'false'}), (2, 0, 0, 'piston', {'facing': 'east', 'extended': 'false', 'sticky': 'false'})] and
            [(0, 0, 0, 'sandstone', {}), (1, 0, 0, 'glass', {}), (2, 0, 0, 'cyan_glazed_terracotta', {'facing': 'east'})])
    assert wait(app, lambda: t.tb.rowCount() == 2 and t.tb.item(1, 2).text().startswith(('done', 'error', 'waiting')), 30)
    print('row2:', [t.tb.item(1, j).text() for j in range(5)]); assert t.tb.item(1, 2).text() == 'waiting for trigger'
    print('viewer shows', v.sc.n, 'frame (start world), title', v.windowTitle()); assert v.sc.n == 1
    v.triggerRequested.emit(1, 0, 0, 'update')   # as the right-click menu does
    assert wait(app, lambda: t.tb.item(1, 2).text().startswith('done'), 30); print('row2 after manual trigger:', [t.tb.item(1, j).text() for j in range(5)])
    # modified file is detected again
    shutil.copy(os.path.join(HERE, 'cases/17/start.litematic'), os.path.join(d, 'x1s.litematic'))
    assert wait(app, lambda: t.tb.item(1, 4).text().startswith('moves'), 30); print('row2 after modification:', [t.tb.item(1, j).text() for j in range(5)])
    assert t.tb.rowCount() == 2
    t.go.setChecked(False); w.close(); print('GUI TEST OK')

if __name__ == '__main__': main()
