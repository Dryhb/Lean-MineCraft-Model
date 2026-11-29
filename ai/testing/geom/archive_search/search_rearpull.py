#!/usr/bin/env python3
"""Random engine search for counterexamples to RearLemma / RearPullGap (slime-free worlds, so every rear block is bare).
  RearLemma   : a moved block with nothing real behind it (along its motion) is pulled (puller at q + 2s).
  RearPullGap : two advances of the same bare rear block (q at t, q+s at u) have u - t >= 6, or a block moved
                sideways out of q + 2s in between.
Usage: search_rearpull.py [n_worlds] [seed]"""
import random, sys
from oracle import run_many
from model import Piston, Obs, RS, SAND, STEP
D = STEP; add = lambda a, b, k=1: tuple(x + k * y for x, y in zip(a, b)); neg = lambda v: tuple(-c for c in v)
DIRS = list(STEP)
from model import Head
def rand_world(rng):
    """seeded pull setup: rear block A at origin, sticky puller P extended at (2,0,0) facing west, head at (1,0,0),
    plus random pistons/observers/redstone around (box x -1..5, y -1..1, z -1..1)."""
    w = {(0, 0, 0): rng.choice([SAND, Piston('east'), Piston('east', sticky=True), Piston(rng.choice(DIRS))]),
         (2, 0, 0): Piston('west', sticky=True, ext=True), (1, 0, 0): Head('west', sticky=True)}
    for _ in range(rng.randint(3, 10)):
        p = (rng.randint(-1, 5), rng.randint(-1, 1), rng.randint(-1, 1))
        if p in w: continue
        r = rng.random()
        w[p] = (Piston(rng.choice(DIRS), sticky=rng.random() < 0.6) if r < 0.6 else
                Obs(rng.choice(DIRS), powered=False) if r < 0.85 else RS if r < 0.93 else SAND)
    obs = [p for p, b in w.items() if b[0] == 'observer']
    trig = [('update', (2, 0, 0))] + ([('fire', rng.choice(obs))] if obs and rng.random() < 0.5 else [])
    return w, trig
def _unused(rng):
    w = {}
    for x in range(6):
        for y in range(2):
            for z in range(2):
                r = rng.random()
                if r < 0.45: continue
                elif r < 0.75: w[(x, y, z)] = Piston(rng.choice(DIRS), sticky=rng.random() < 0.6)
                elif r < 0.85: w[(x, y, z)] = Obs(rng.choice(DIRS), powered=False)
                elif r < 0.9: w[(x, y, z)] = RS
                else: w[(x, y, z)] = SAND
    obs = [p for p, b in w.items() if b[0] == 'observer']
    trig = [('fire', rng.choice(obs))] if obs and rng.random() < 0.7 else [('update', rng.choice(list(w)))] if w else []
    return w, trig
def moves(tick):
    B, pulls = [], set()
    for e in tick.log:
        if e[0] != 'be': continue
        _, _, x, y, z, mv, d, isx, src = e; f = D[d]; q = (x, y, z)
        if not src: s = f if isx else neg(f); B.append((add(q, s, -1), s))
        elif not isx and 'piston' in mv and 'head' not in mv: pulls.add((q, neg(f)))
    return B, pulls
def realp(b): return b is not None and b[0] not in ('air', 'head')
PAIRS = []
def check(w, tr):
    bad = []; M = [moves(t) for t in tr]
    for t in range(1, len(tr)):
        W = tr[t - 1].world
        for q, s in M[t][0]:
            if realp(W.get(add(q, s, -1))): continue
            if (add(q, s, 2), s) not in M[t][1]: bad.append(('RearLemma', t, q, s)); continue
            q1 = add(q, s)
            for u in range(t + 1, len(tr)):
                if (q1, s) in set(M[u][0]):
                    if realp(tr[u - 1].world.get(add(q1, s, -1))): break
                    side = any(src == add(q, s, 2) and sum(a * b for a, b in zip(m, s)) == 0
                               for v in range(t + 1, u) for src, m in M[v][0])
                    PAIRS.append((u - t, side))
                    if u - t < 6 and not side: bad.append(('RearPullGap', t, u, q, s))
                    break
    return bad
def main(n, seed):
    rng = random.Random(seed); jobs = [rand_world(rng) for _ in range(n)]
    res = run_many([(w, tg, 24) for w, tg in jobs])
    stats = dict(worlds=n, oos=0, rear_moves=0, viol=0); shown = 0
    for (w, tg), tr in zip(jobs, res):
        if tr is None or tr.oos: stats['oos'] += 1; continue
        for t in range(1, len(tr)):
            stats['rear_moves'] += sum(1 for q, s in moves(tr[t])[0] if not realp(tr[t - 1].world.get(add(q, s, -1))))
        b = check(w, tr)
        if b:
            stats['viol'] += 1
            if shown < 3: shown += 1; print('COUNTEREXAMPLE', b[:3], 'world', w, 'trig', tg)
    from collections import Counter
    stats['pairs'] = len(PAIRS); stats['gap_hist'] = dict(sorted(Counter(g for g, _ in PAIRS).items())); stats['side'] = sum(1 for _, x in PAIRS if x)
    print(stats)
if __name__ == '__main__': main(int(sys.argv[1]) if len(sys.argv) > 1 else 500, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
