#!/usr/bin/env python3
"""Fastest periodic ROW machines with magic power  power(x, t).
A machine = blocks in the row y = 0, z = 0 (optionally a second layer y = 1 for slime experiments).  Power = redstone
blocks on the layer y = -1, placed/removed at the start of ticks (driver lean/.lake/build/bin/umsched, the real engine);
RS at (x,-1,0) powers only the block at (x,0,0).  A schedule = power set per tick.  Search: BFS/beam over power sets
(≤ K toggles per tick), dedupe on (machine world, power set).  A period is found when the machine equals its start
shifted by (d,0,0) with no power and no 0-tick; speed = d / T blocks per tick.
Usage: rows.py LAYOUT [maxT] [K] [beam]   LAYOUT chars per x: E piston east, e sticky east, W sticky west, w piston west,
       S sandstone, L slime, . air;  a second row (y = 1) after '/'.  Example: rows.py "E.W" 14"""
import json, subprocess, sys, tempfile, os, itertools
from concurrent.futures import ThreadPoolExecutor
BIN = os.path.join(os.path.dirname(__file__), '../../lean/.lake/build/bin/umsched')
CAP = ['systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=2G', '-p', 'MemorySwapMax=0']
CH = {'E': 'piston sticky=0 facing=east extended=0', 'e': 'piston sticky=1 facing=east extended=0',
      'W': 'piston sticky=1 facing=west extended=0', 'w': 'piston sticky=0 facing=west extended=0',
      'S': 'sandstone', 'L': 'slime_block'}
def layout_world(lay):
    rows = lay.split('/'); w = []
    for y, row in enumerate(rows):
        for x, c in enumerate(row):
            if c != '.': w.append('%d %d 0 %s' % (x, y, CH[c]))
    return w
def run(world, sched, T):
    with tempfile.TemporaryDirectory() as d:
        open(d + '/s', 'w').write('\n'.join(world) + '\n')
        open(d + '/c', 'w').write('\n'.join(sched) + '\n')
        r = subprocess.run([BIN, d + '/s', d + '/c', str(T)], capture_output=True, text=True)
    return [json.loads(l) for l in r.stdout.splitlines()]
def sched_of(powers):
    """powers: list of frozensets (power set at the start of tick 1..T) -> schedule lines"""
    out, prev = [], frozenset()
    for t, P in enumerate(powers, 1):
        for c in P - prev: x, py = (c, -1) if isinstance(c, int) else c; out.append('%d %d %d 0 redstone_block' % (t, x, py))
        for c in prev - P: x, py = (c, -1) if isinstance(c, int) else c; out.append('%d %d %d 0 air' % (t, x, py))
        prev = P
    return out
def machine(tick): return frozenset((b[0], b[1], b[3]) for b in tick['blocks'] if 0 <= b[1] <= 1)
def norm(m):
    if not m: return m, 0
    mx = min(x for x, _, _ in m); return frozenset((x - mx, y, s) for x, y, s in m), mx
def search(lay, maxT=14, K=1, beam=400):
    world = layout_world(lay)
    start = norm(frozenset((int(l.split()[0]), int(l.split()[1]), None) for l in world))[0]
    t0 = run(world, [], 1)[0]; start_m, sx = norm(machine(t0))   # resting state (no power) after one idle tick
    frontier = [([], machine(t0))]; seen = set(); best = None
    with ThreadPoolExecutor(12) as ex:
        for T in range(1, maxT + 1):
            cand = []
            for pw, m0 in frontier:
                prev = pw[-1] if pw else frozenset()
                xs = {(x, -1 if y == 0 else 2) for x, y, st in m0 if st.startswith(('piston', 'sticky_piston'))} | set(prev)
                for k in range(K + 1):
                    for tog in itertools.combinations(sorted(xs), k): cand.append(pw + [prev ^ frozenset(tog)])
            res = list(ex.map(lambda pw: (pw, run(world, sched_of(pw), len(pw))), cand))
            nxt = []
            for pw, tr in res:
                if not tr or tr[-1]['oos'] or tr[-1]['zt']: continue
                m = machine(tr[-1]); nm, mx = norm(m)
                key = (m, tuple(pw[-3:]))
                if key in seen: continue
                seen.add(key)
                if not pw[-1] and nm == start_m and mx > sx:
                    sp = (mx - sx) / T
                    if best is None or sp > best[0]: best = (sp, T, mx - sx, pw); print('PERIOD', lay, 'T=%d d=%d speed=%.4f b/gt' % (T, mx - sx, sp), flush=True)
                nxt.append((-(sum(x for x, _, _ in m)), len(pw[-1]), pw, m))
            nxt.sort(key=lambda z: (z[0], z[1])); frontier = [(pw, m) for _, _, pw, m in nxt[:beam]]
            if not frontier: break
    return best
if __name__ == '__main__':
    a = sys.argv; b = search(a[1], int(a[2]) if len(a) > 2 else 14, int(a[3]) if len(a) > 3 else 1, int(a[4]) if len(a) > 4 else 400)
    print('BEST', a[1], b if b is None else (round(b[0], 4), 'T', b[1], 'd', b[2], [sorted(p) for p in b[3]]))
