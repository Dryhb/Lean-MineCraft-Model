#!/usr/bin/env python3
"""wsim_check.py: compare the C engine (c/umcases) with the REAL Beta 1.7.3 game code (oracle/WSim.java) tick by tick.

  python3 tests/wsim_check.py random N SEED [ticks]    N random block scenarios (pistons, rails, lever, slabs, stairs, fences, trapdoors, sponge ...)
  python3 tests/wsim_check.py rails N SEED [ticks]     N floor scenarios with rail networks, levers, pistons
  python3 tests/wsim_check.py lines N SEED [ticks]     N rolling-cart scenarios on rail lines (powered / detector / slopes / obstacles)
  python3 tests/wsim_check.py carts N SEED [ticks]     N entity scenarios: the 3 minecart types on rails / derailed, pistons pushing carts
  python3 tests/wsim_check.py boats N SEED [ticks]     N floor scenarios with boats (fast / falling / colliding) mixed with minecarts
  ORACLE_ONLY=1: run only the Java oracle (report JAVA-ERROR traces and sanity counters)

Both sides print the same canonical trace (blocks, tile entities, pending ticks, entities; doubles as raw hex bits); the traces must be
byte-identical. A C run that stops with ABORT 253/254 is compared up to its last complete tick. Files: oracle/out/sc/ (git-ignored)."""
import os, random, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MODEL = os.path.dirname(HERE)
OUT = os.path.join(MODEL, 'oracle', 'out', 'sc')
UMC = os.path.join(MODEL, 'c', 'umcases')
Y0 = 60
ORACLE_ONLY = os.environ.get('ORACLE_ONLY', '0') == '1'


def rand_block(rng):
    r = rng.random(); f = rng.randrange(6)
    if r < 0.28: return None
    if r < 0.38: return 'stone'
    if r < 0.42: return 'glass'
    if r < 0.45: return 'sponge'
    if r < 0.48: return 'soul_sand'
    if r < 0.50: return 'glowstone'
    if r < 0.62: return '%s meta=%d' % (rng.choice(['piston', 'sticky_piston']), f | (8 if rng.random() < 0.1 else 0))
    if r < 0.66: return 'piston_head meta=%d' % (f | rng.choice([0, 8]))
    if r < 0.72: return 'lever meta=%d' % (rng.randrange(1, 7) | (8 if rng.random() < 0.5 else 0))
    if r < 0.76: return 'stone_slab meta=%d' % rng.choice([0, 0, 1])
    if r < 0.78: return 'double_stone_slab'
    if r < 0.82: return 'wooden_stairs meta=%d' % rng.randrange(4)
    if r < 0.85: return 'fence'
    if r < 0.89: return 'trapdoor meta=%d' % rng.randrange(8)
    if r < 0.93: return 'rail meta=%d' % rng.randrange(10)
    if r < 0.96: return 'powered_rail meta=%d' % (rng.randrange(6) | rng.choice([0, 8]))
    return 'detector_rail meta=%d' % (rng.randrange(6) | rng.choice([0, 8]))


def random_scenario(rng):
    n = rng.choice([3, 4, 5]); start = []
    for x in range(n):
        for y in range(n):
            for z in range(n):
                b = rand_block(rng)
                if b: start.append('%d %d %d %s' % (x, y + Y0, z, b))
    return start, rand_trig(rng, n, n)


def rand_trig(rng, n, h):
    trig = []
    for _ in range(rng.randint(1, 3)):
        x, y, z = rng.randrange(-1, n + 1), rng.randrange(-1, h + 1) + Y0, rng.randrange(-1, n + 1)
        k = rng.random()
        if k < 0.35: trig.append('pulse %d %d %d meta=%d' % (x, y, z, rng.randrange(1, 7)))
        elif k < 0.55: trig.append('poke %d %d %d %s' % (x, y, z, rng.choice(['stone', 'sponge', 'glass', 'slab_', 'fence', 'rail', 'piston meta=3', 'sticky_piston meta=1']).replace('slab_', 'stone_slab')))
        elif k < 0.7: trig.append('poke %d %d %d air' % (x, y, z))
        elif k < 0.85: trig.append('use %d %d %d' % (x, y, z))
        else: trig.append('update %d %d %d' % (x, y, z))
    return trig


def rails_scenario(rng):
    W = rng.choice([4, 6, 8]); start = ['%d %d %d stone' % (x, Y0, z) for x in range(W) for z in range(W) if rng.random() < 0.95]
    for x in range(W):
        for z in range(W):
            r = rng.random()
            if r < 0.5: b = rng.choice(['powered_rail', 'powered_rail', 'detector_rail', 'rail', 'rail']) + ' meta=%d' % rng.choice([0, 1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 7] if rng.random() < 0.3 else [0, 1])
            elif r < 0.58: b = 'lever meta=%d' % (rng.randrange(1, 7) | rng.choice([0, 8]))
            elif r < 0.66: b = 'stone'
            elif r < 0.76: b = '%s meta=%d' % (rng.choice(['piston', 'sticky_piston']), rng.randrange(6))
            else: continue
            if b.startswith('powered_rail') or b.startswith('detector_rail'):
                m = int(b.split('=')[1]);
                if rng.random() < 0.3: b = b.split()[0] + ' meta=%d' % (m | 8 if (m & 7) < 6 else m)
            start.append('%d %d %d %s' % (x, Y0 + 1, z, b))
            if rng.random() < 0.15: start.append('%d %d %d %s' % (x, Y0 + 2, z, rng.choice(['stone', 'rail meta=0', 'powered_rail meta=1', 'lever meta=5'])))
    trig = []
    for _ in range(rng.randint(1, 4)):
        x, z = rng.randrange(-1, W + 1), rng.randrange(-1, W + 1); y = Y0 + rng.choice([1, 1, 2, 0])
        k = rng.random()
        if k < 0.35: trig.append('pulse %d %d %d meta=%d' % (x, y, z, rng.randrange(1, 7)))
        elif k < 0.5: trig.append('use %d %d %d' % (x, y, z))
        elif k < 0.65: trig.append('poke %d %d %d air' % (x, y, z))
        elif k < 0.8: trig.append('poke %d %d %d %s meta=%d' % (x, y, z, rng.choice(['rail', 'powered_rail', 'detector_rail']), rng.choice([0, 1])))
        else: trig.append('update %d %d %d' % (x, y, z))
    return start, trig


def carts_scenario(rng):
    start, trig = rails_scenario(rng)
    W = max(int(l.split()[0]) for l in start) + 1
    for _ in range(rng.randint(1, 5)):
        x, z = rng.randrange(W) + rng.choice([0.5, rng.random()]), rng.randrange(W) + rng.choice([0.5, rng.random()])
        v = lambda a: '%.3f' % rng.uniform(-a, a)
        t = rng.choice(['minecart', 'chest_minecart', 'furnace_minecart'])
        extra = ''
        if t == 'furnace_minecart': extra = ' fuel=%d pushx=%s pushz=%s seed=%d' % (rng.choice([0, 3, 40]), v(1), v(1), rng.randrange(1000))
        start.append('entity %s %.4f %.4f %.4f %s %s %s%s' % (t, x, Y0 + 1 + rng.choice([0.0, 0.0625, 0.5, 1.2]), z, v(0.4), rng.choice(['0', v(0.2)]), v(0.4), extra))
    return start, trig


def boats_scenario(rng):
    """rails_scenario floor (rails, pistons, levers, obstacles) with boats (often fast: >= 0.15 into a wall breaks them, boat-boat
    pushes, falls) mixed with minecarts (solid boat boxes, detector rails ignore boats)."""
    start, trig = rails_scenario(rng)
    W = max(int(l.split()[0]) for l in start) + 1
    v = lambda a: '%.3f' % rng.uniform(-a, a)
    for _ in range(rng.randint(1, 6)):
        if rng.random() < 0.7:
            x, z = rng.randrange(W) + rng.random(), rng.randrange(W) + rng.random()
            start.append('entity boat %.4f %.4f %.4f %s %s %s seed=%d' % (x, Y0 + 1 + rng.choice([0.0, 0.0, 0.0625, 0.5, 2.3]), z,
                         v(rng.choice([0.1, 0.4, 0.6])), rng.choice(['0', v(0.3)]), v(rng.choice([0.1, 0.4, 0.6])), rng.randrange(1000)))
        else:
            t = rng.choice(['minecart', 'chest_minecart', 'furnace_minecart'])
            x, z = rng.randrange(W) + rng.choice([0.5, rng.random()]), rng.randrange(W) + rng.choice([0.5, rng.random()])
            ex = ' fuel=%d pushx=%s pushz=%s seed=%d' % (rng.choice([0, 40]), v(1), v(1), rng.randrange(1000)) if t == 'furnace_minecart' else ''
            start.append('entity %s %.4f %.4f %.4f %s 0 %s%s' % (t, x, Y0 + 1, z, v(0.4), v(0.4), ex))
    return start, trig


def lines_scenario(rng):
    """straight / bent rail lines on a stone floor with powered / detector rails, slopes, a lever, carts rolling, obstacles and a piston."""
    L = rng.choice([8, 12, 16]); start = ['%d %d %d stone' % (x, Y0, z) for x in range(-1, L + 1) for z in range(-1, 4)]
    zr = rng.choice([1, 2]); y = Y0 + 1
    for x in range(L):
        r = rng.random()
        if r < 0.05 and x > 2:   # step up: stone below the next rail, ascending rail before it
            start.append('%d %d %d stone' % (x + 1, y, zr)); start.append('%d %d %d rail meta=2' % (x, y, zr)); y += 1; start.append('%d %d %d stone' % (x, y - 1, zr)) if False else None
            continue
        k = rng.choice(['rail', 'rail', 'powered_rail', 'powered_rail', 'detector_rail']); m = 1 | (8 if k != 'rail' and rng.random() < 0.5 else 0)
        start.append('%d %d %d %s meta=%d' % (x, y, zr, k, m))
        if rng.random() < 0.07: start.append('%d %d %d %s' % (x, y + 1, zr, rng.choice(['glass', 'fence', 'soul_sand'])))
        if rng.random() < 0.08: start.append('%d %d %d %s' % (x, y - 1 + 0, zr + 1, 'lever meta=%d' % rng.choice([5 | 8, 5])))
    start = [l for l in start if True]
    if rng.random() < 0.5: start.append('%d %d %d %s meta=%d' % (L, Y0 + 1, zr, rng.choice(['stone', 'fence', 'glass']), 0))
    if rng.random() < 0.5: start.append('%d %d %d %s meta=%d' % (rng.randrange(L), Y0 + 1, zr + 1, rng.choice(['piston', 'sticky_piston']), rng.choice([2, 3, 5, 4])))
    for _ in range(rng.randint(1, 4)):
        t = rng.choice(['minecart', 'chest_minecart', 'furnace_minecart']); v = lambda a: '%.3f' % rng.uniform(-a, a)
        ex = ' fuel=%d pushx=%s pushz=%s seed=%d' % (rng.choice([0, 5, 100]), v(1), v(1), rng.randrange(99)) if t == 'furnace_minecart' else ''
        start.append('entity %s %.4f %.4f %.4f %s 0 %s%s' % (t, rng.uniform(0, L - 1) if rng.random() < 0.7 else rng.randrange(L) + 0.5, Y0 + 1, zr + rng.choice([0.5, 0.5, 0.3]), v(0.3), rng.choice(['0', v(0.1)]), ex))
    trig = []
    for _ in range(rng.randint(0, 2)):
        x = rng.randrange(L); k = rng.random()
        if k < 0.5: trig.append('pulse %d %d %d meta=%d' % (x, Y0 + 1, zr + 2, rng.choice([5, 3, 4])))
        else: trig.append('use %d %d %d' % (x, Y0 + 1, zr + 1))
    if not trig: trig = ['noauto']
    return start, trig


def write_case(i, mode, start, trig):
    os.makedirs(OUT, exist_ok=True)
    s, t = os.path.join(OUT, '%s_%d.start' % (mode, i)), os.path.join(OUT, '%s_%d.trig' % (mode, i))
    open(s, 'w').write('\n'.join(start) + '\n'); open(t, 'w').write('\n'.join(trig) + '\n')
    return s, t


def main():
    mode, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); ticks = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    gen = {'random': random_scenario, 'rails': rails_scenario, 'carts': carts_scenario, 'lines': lines_scenario, 'boats': boats_scenario}[mode]
    rng = random.Random(seed); cases = []
    for i in range(n):
        st, tr = gen(rng); s, t = write_case(i, mode, st, tr); cases.append((i, s, t))
    lst = os.path.join(OUT, '%s_list.txt' % mode)
    open(lst, 'w').write(''.join('%s %s %d %s.java\n' % (s, t, ticks, s[:-6]) for _, s, t in cases))
    subprocess.run([os.path.join(MODEL, 'oracle', 'run.sh'), 'WSim', '--batch', lst], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    bad = jerr = abort = checked = jerr_ok = 0; first = []
    for i, s, t in cases:
        j = open(s[:-6] + '.java').read()
        if ORACLE_ONLY and not j.startswith('JAVA-ERROR'): continue
        c = '' if ORACLE_ONLY else subprocess.run([UMC, s, t, str(ticks)], capture_output=True, text=True).stdout
        if j.startswith('JAVA-ERROR'):      # Java crashed (NullPointerException ...): the C engine must report out-of-scope 253
            if 'ABORT 253' in c: jerr_ok += 1
            else: jerr += 1; first.append((i, j.strip()[:160]))
            continue
        ab = 'ABORT' in c
        if ab:
            abort += 1; c = c[:c.index('ABORT')]
            k = c.rfind('\nT ')     # drop the partial tick
            c = c[:k + 1] if k >= 0 else ''
        checked += 1
        if c != j[:len(c)] or (not ab and c != j):
            bad += 1
            if len(first) < 5:
                cl, jl = c.split('\n'), j.split('\n')
                d = next((k for k in range(min(len(cl), len(jl))) if cl[k] != jl[k]), min(len(cl), len(jl)))
                first.append((i, 'line %d C=%r J=%r' % (d, cl[d] if d < len(cl) else None, jl[d] if d < len(jl) else None)))
    print('%s N=%d seed=%d ticks=%d: compared %d, DIFF %d, java-crash matched by C OOS 253: %d, java-crash NOT matched: %d, C-abort(253/254) after identical prefix %d' % (mode, n, seed, ticks, checked, bad, jerr_ok, jerr, abort))
    for f in first: print('  case', f)
    sys.exit(1 if bad or jerr else 0)


if __name__ == '__main__': main()
