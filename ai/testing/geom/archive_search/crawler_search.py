#!/usr/bin/env python3
"""Search slime-free worlds for repeated pulls of a bare rear block (to exercise RearPullGap), and record the
fastest repeat gap seen with/without a sideways move.  Structured random worlds: a row along x of pistons/observers
facing ±x plus a few helper cells above/beside; trigger = fire a random observer.  Usage: crawler_search.py N seed"""
import random, sys
from collections import Counter
from oracle import run_many
from model import Piston, Obs, RS, SAND, STEP
import search_rearpull as R
X = ['east', 'west']
def gen(rng):
    w = {}
    L = rng.randint(3, 6)
    for x in range(L):
        r = rng.random()
        if r < 0.65: w[(x, 0, 0)] = Piston(rng.choice(X), sticky=rng.random() < 0.6, ext=False)
        elif r < 0.9: w[(x, 0, 0)] = Obs(rng.choice(X + ['up', 'down']), powered=False)
        else: w[(x, 0, 0)] = SAND
    for _ in range(rng.randint(1, 5)):
        p = (rng.randint(0, L - 1), rng.choice([1, -1, 0]), rng.choice([0, 1, -1]))
        if p in w or p[1:] == (0, 0): continue
        r = rng.random()
        w[p] = Obs(rng.choice(list(STEP)), powered=False) if r < 0.5 else Piston(rng.choice(list(STEP)), sticky=rng.random() < 0.5) if r < 0.85 else RS
    obs = [p for p, b in w.items() if b[0] == 'observer']
    return w, ([('fire', rng.choice(obs))] if obs else [('update', rng.choice(list(w)))])
def main(n, seed):
    rng = random.Random(seed); jobs = [gen(rng) for _ in range(n)]
    out = run_many([(w, tg, 40) for w, tg in jobs], workers=12)
    viol = 0; R.PAIRS.clear(); best = None
    for (w, tg), tr in zip(jobs, out):
        if tr is None or tr.oos: continue
        k0 = len(R.PAIRS); b = R.check(w, tr)
        if b: viol += 1; print('VIOL', b[:2], w, tg)
        if len(R.PAIRS) > k0 and best is None: best = (w, tg, R.PAIRS[k0:])
    print({'worlds': n, 'pairs': len(R.PAIRS), 'gaps': dict(sorted(Counter(R.PAIRS).items())), 'viol': viol})
    if best: print('example repeat-pull world:', best)
if __name__ == '__main__': main(int(sys.argv[1]), int(sys.argv[2]))
