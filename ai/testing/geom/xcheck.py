#!/usr/bin/env python3
"""Cross-check harness: model.py (Python mirror) vs the Lean model on random small worlds.
For every cell: signalAt, hasNeighborSignal, pistonSignal (6 facings), isPushable (6 dirs x allowDestroy x 6 conn);
for every piston cell: resolve for 6 dirs x {extend,retract} (ok flag + toPush/toDestroy lists in order) and the
block events queued by checkIfExtend; plus UPDATE_ORDER/SHAPE_ORDER.  Also checks D4 symmetry of the static rules.
usage: xcheck.py [n_worlds=300] [seed=1]     (one memory-capped Lean process, ~1-2 min)"""
import os, random, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
from oracle import to_line, LEAN, CAP

HERE = os.path.dirname(os.path.abspath(__file__))


def pstr(p): return '%d,%d,%d' % p
def bit(x): return '1' if x else '0'


def py_world_text(box, w):
    """Expected Lean output for one world (same text format as XCheck.lean)."""
    (x0, y0, z0), (x1, y1, z1) = box
    out = ['WORLD']
    for x in range(x0, x1 + 1):
        for y in range(y0, y1 + 1):
            for z in range(z0, z1 + 1):
                p = (x, y, z); b = get(w, p)
                sigs = ' '.join(str(signal_at(w, p, d)) for d in VALUES)
                ps = ''.join(bit(piston_signal(w, p, f)) for f in VALUES)
                push = ''.join(bit(is_pushable(b, d, al, c)) for d in VALUES for al in (False, True) for c in VALUES)
                out.append(f'C {pstr(p)} {sigs} {bit(has_neighbor_signal(w, p))} {ps} {push}')
                if b[0] == 'piston':
                    for di, d in enumerate(VALUES):
                        for e in (False, True):
                            ok, tp, td = resolve(w, p, d, e)
                            out.append(f'R {pstr(p)} {di} {bit(e)} {bit(ok)} {" ".join(map(pstr, tp))} / {" ".join(map(pstr, td))}')
                    evs = [f'{pstr(q)}:{t}:{b0}:{b1}' for q, t, b0, b1 in check_if_extend(w, p)]
                    out.append(f'X {pstr(p)} {" ".join(evs)}')
    return [l.rstrip() for l in out]


def rand_world(rng, dim, kinds, dens):
    w = {}
    for p in [(x, y, z) for x in range(dim[0]) for y in range(dim[1]) for z in range(dim[2])]:
        if rng.random() > dens: continue
        k = rng.choice(kinds)
        f = rng.choice(VALUES)
        w[p] = {'sand': SAND, 'glass': GLASS, 'rs': RS, 'slime': SLIME, 'honey': HONEY, 'obs': Obs(f, rng.random() < .7),
                'obsoff': Obs(f, False), 'terra': Terracotta(f), 'note': Note('harp', 3, rng.random() < .5),
                'lamp': Lamp(rng.random() < .5), 'piston': Piston(f, rng.random() < .5, rng.random() < .4),
                'head': Head(f, rng.random() < .5, rng.random() < .5)}[k]
    return w


def gen_worlds(n, seed):
    rng = random.Random(seed)
    mix = ['sand', 'glass', 'rs', 'slime', 'honey', 'obs', 'obsoff', 'terra', 'note', 'lamp', 'piston', 'piston', 'head']
    slimy = ['slime'] * 5 + ['honey'] * 2 + ['sand', 'piston', 'piston', 'terra', 'glass', 'rs', 'obs']
    worlds = []
    for i in range(n):
        if i % 3 == 2: w = rand_world(rng, (5, 3, 5), slimy, rng.choice([.5, .7, .9]))      # resolver stress (12-limit)
        elif i % 3 == 1: w = rand_world(rng, (4, 4, 4), mix, .45)
        else: w = rand_world(rng, (3, 3, 3), mix, .7)
        worlds.append(w)
    return worlds


def box_of(w):
    lo = tuple(min(p[i] for p in w) - 1 for i in range(3)); hi = tuple(max(p[i] for p in w) + 1 for i in range(3))
    return lo, hi


def check_symmetry(worlds):
    """D4 invariance of the static rules (counts of failures)."""
    bad = 0
    for w in worlds:
        for g in D4[1:]:
            ww = sym_world(g, w)
            for p in list(w)[:6]:
                for f in VALUES:
                    q = sym_pos(g, p)
                    if piston_signal(w, p, f) != piston_signal(ww, q, sym_dir(g, f)): bad += 1
                b = get(w, p)
                if b[0] == 'piston':
                    for d in VALUES:
                        for e in (False, True):
                            r1 = resolve(w, p, d, e); r2 = resolve(ww, q := sym_pos(g, p), sym_dir(g, d), e)
                            if (r1[0], sorted(map(lambda x: sym_pos(g, x), r1[1]))) != (r2[0], sorted(r2[1])) and r1[0] and r2[0]: bad += 1
                            if r1[0] != r2[0]: bad += 1
    return bad


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    worlds = gen_worlds(n, seed)
    lines = []
    for w in worlds:
        lo, hi = box_of(w)
        lines.append('%d %d %d %d %d %d | ' % (lo + hi) + ' ; '.join(to_line(p, b) for p, b in w.items()))
    r = subprocess.run(CAP + ['lake', 'env', 'lean', '--run', os.path.join(HERE, 'XCheck.lean')],
                       input='\n'.join(lines) + '\n', capture_output=True, text=True, cwd=LEAN)
    lean = [l.rstrip() for l in r.stdout.split('\n') if l.strip()]
    if not lean or not lean[0].startswith('ORDER'):
        print('Lean failed:', r.stdout[:500], r.stderr[:2000]); sys.exit(2)
    exp = ['ORDER ' + ' '.join(UPDATE_ORDER) + ' ' + ' '.join(SHAPE_ORDER)]
    for w in worlds: exp += py_world_text(box_of(w), w)
    nd = 0
    for i, (a, b) in enumerate(zip(lean, exp)):
        if a != b:
            nd += 1
            if nd <= 5: print(f'DIFF line {i}\n lean: {a}\n  py : {b}')
    if len(lean) != len(exp): print('LENGTH', len(lean), len(exp)); nd += 1
    ncell = sum(1 for l in exp if l[0] == 'C'); nres = sum(1 for l in exp if l[0] == 'R')
    nresok = sum(1 for l in exp if l[0] == 'R' and l.split()[4] == '1')
    nev = sum(1 for l in exp if l[0] == 'X' and len(l.split()) > 2)
    print(f'worlds={n} cells={ncell} resolves={nres} (ok={nresok}) recheck-events={nev} lines={len(exp)} DIFFS={nd}')
    print('D4 symmetry violations of static rules:', check_symmetry(worlds[:60]))
    sys.exit(1 if nd else 0)


if __name__ == '__main__':
    main()
