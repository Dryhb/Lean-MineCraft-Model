#!/usr/bin/env python3
"""Unit test of watcher.py on copies of existing cases (scratch folder) + synthetic worlds for stages b/c and the time budget.
Run: testing/.venv/bin/python testing/test_watcher.py"""
import os, sys, shutil, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import watcher, run_case

def check(ok, msg): print(('ok   ' if ok else 'FAIL ') + msg); ok or sys.exit(1)

def main():
    run_case.build(); sc = tempfile.mkdtemp(prefix='um_wtest_')
    try:
        for c, n in (('17', '17s.litematic'), ('10gt_e', '10gt_es.litematic')): shutil.copy(os.path.join(HERE, 'cases', c, 'start.litematic'), os.path.join(sc, n))
        tr = watcher.Tracker(); rx = __import__('re').compile(watcher.DEFAULT_RE); open(os.path.join(sc, 'other.txt'), 'w').write('x')
        f = watcher.scan(sc, rx); check(sorted(os.path.basename(p) for p in f) == ['10gt_es.litematic', '17s.litematic'], 'scan regex filter')
        check(tr.poll(f) == [] and len(tr.poll(f)) == 2 and tr.poll(f) == [], 'tracker: ready after 2 stable polls, once')
        for n in ('17s.litematic', '10gt_es.litematic'):
            w = watcher.read_world(os.path.join(sc, n)); r = watcher.search(w)
            b = r['best']; print('   %s: %s -> %s, search %.3fs, %d candidates' % (n, watcher.trig_label(b[0]), watcher.describe(b[1]), r['elapsed'], r['n']))
            tj, m, k = watcher.run_final(w, b[0], r['workdir']); print('   final run: %d ticks, %s' % (k, watcher.describe(m)))
            if n.startswith('10gt'): check(b[1]['flying'] and abs(b[1]['bps'] - 2.0) < 1e-9 and k == 100, '10gt_e flying machine 2.00 b/s, rerun with 100 ticks')
            else: check(b[0][0] == 'fire' and b[1]['moved'] and k == 20, '17: observer fire that moves things, 20 ticks')
            check(r['elapsed'] < 1.5, 'search time < 1.5 s'); shutil.rmtree(r['workdir'])
        # stage c: extended piston held by a redstone block, no observers -> remove the block
        P = lambda e: {'extended': e, 'facing': 'east'}
        w = {(0, 0, 0): ('piston', P('true')), (1, 0, 0): ('piston_head', {'facing': 'east', 'type': 'normal', 'short': 'false'}), (0, 1, 0): ('redstone_block', {})}
        r = watcher.search(w); b = r['best']; print('   stage c:', watcher.trig_label(b[0]), watcher.describe(b[1]))
        check(b[0][0] == 'air' and b[1]['moved'], 'stage c: removing the redstone block moves the piston'); shutil.rmtree(r['workdir'])
        # stage b: retracted piston next to a redstone block, no observers -> update makes it extend
        w = {(0, 0, 0): ('piston', P('false')), (0, 1, 0): ('redstone_block', {}), (5, 0, 0): ('sandstone', {})}
        r = watcher.search(w); b = r['best']; print('   stage b:', watcher.trig_label(b[0]), watcher.describe(b[1]))
        check(b[0][0] == 'update' and b[1]['moved'], 'stage b: piston update'); shutil.rmtree(r['workdir'])
        # nothing
        r = watcher.search({(0, 0, 0): ('sandstone', {})}); check(r['best'] is None and r['n'] == 0, 'no candidates -> nothing'); shutil.rmtree(r['workdir'])
        # budget: 3000 observers (each 20 ticks) must stop near 1 s
        w = {(3 * i, 0, 3 * j): ('observer', {'facing': 'east', 'powered': 'false'}) for i in range(60) for j in range(50)}
        r = watcher.search(w, budget=1.0); print('   budget: %d of 3000 candidates finished, %.3fs, timed_out=%s' % (r['n'], r['elapsed'], r['timed_out']))
        check(r['timed_out'] and r['elapsed'] < 1.6, 'budget respected (stops early, keeps best so far)'); shutil.rmtree(r['workdir'])
    finally: shutil.rmtree(sc, ignore_errors=True)
    print('ALL OK')

if __name__ == '__main__': main()
