#!/usr/bin/env python3
"""Three example queries (each a few lines on the framework).  usage: examples.py [1|2|3]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
from search import *
import oracle


def e1_cut_offsets():
    """Which single-cell replacements within radius 2 cut a piston's power?  (static, exact via the mirror)"""
    world = {(0, 0, 0): Obs('west'), (1, 0, 0): SAND, (1, 0, 1): Piston('up')}     # observer (output behind = east) -> conductor -> piston (side)
    p, f = (1, 0, 1), 'up'
    assert piston_signal(world, p, f)
    cuts = {}
    for q, b, w in single_changes(world, cube(2), [AIR, GLASS, SAND, SLIME, RS, Obs('west', False)]):
        if q != p and not piston_signal(w, p, f): cuts.setdefault(q, []).append(b[0])
    for q in sorted(cuts): print('  replace', q, 'by', cuts[q])
    return cuts


def e2_push_line():
    """Does a line of k slime blocks in front of a powered piston extend?  static resolver vs the real engine."""
    jobs, stat = [], []
    for k in range(1, 15):
        w = {(0, 0, 0): Piston('east')}
        for i in range(k): w[(1 + i, 0, 0)] = SLIME
        stat.append(resolve(w, (0, 0, 0), 'east', True)[0])
        jobs.append((w, [('poke', (0, 1, 0), RS)], 8))
    dyn = [t[-1].n_extended() == 1 for t in oracle.run_many(jobs)]
    for k, (s, d) in enumerate(zip(stat, dyn), 1): print(f'  k={k:2d} static_ok={s} engine_extended={d}', '' if s == d else '  MISMATCH')
    return stat == dyn


def e3_orbits():
    """Symmetry-reduced enumeration: worlds = sticky piston + <=2 blocks from {slime, honey} within radius 1 of its head;
    how many distinct worlds / D4 orbits, and the max pushed-structure size."""
    base = {(0, 0, 0): Piston('east', True)}
    region = [(x + 1, y, z) for x, y, z in cube(1)]
    allw = enumerate_worlds(region, [SLIME, HONEY], 2, base, group=IDENTITY)
    orb = dedupe(allw, D4)
    best = max(len(resolve(w, (0, 0, 0), 'east', True)[1]) for w in orb if resolve(w, (0, 0, 0), 'east', True)[0])
    print(f'  worlds={len(allw)} D4-orbits={len(orb)} max pushed={best}')


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else '123'
    if '1' in which: print('E1 cut offsets'); e1_cut_offsets()
    if '2' in which: print('E2 push line'); print('  agree:', e2_push_line())
    if '3' in which: print('E3 orbits'); e3_orbits()
