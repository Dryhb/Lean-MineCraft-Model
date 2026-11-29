#!/usr/bin/env python3
"""Numeric check of RearPullGap on test-bench traces: a bare rear block (nothing real behind along s, no slime/honey
at or next to it) advanced along s at tick t; if its next advance (from q+s, again bare rear) is at tick u, then
u - t >= 6 or the cell q+2s was emptied sideways (a block moved out of it perpendicular to s) in ticks t+1..u-1.
Also records HOW bare rear blocks move (pull / push-from-behind / other) and the gap histogram."""
import json, glob, os, sys
from collections import Counter
D = {'down': (0,-1,0), 'up': (0,1,0), 'north': (0,0,-1), 'south': (0,0,1), 'west': (-1,0,0), 'east': (1,0,0)}
add = lambda a, b, k=1: tuple(x + k * y for x, y in zip(a, b))
neg = lambda v: tuple(-c for c in v)
STICKY = ('slime_block', 'honey_block')
def moved(tick):
    """-> list of (src q, motion s) for non-source BEs, list of pull pistons (p, s)"""
    B, pulls = [], []
    for e in tick.get('log', []):
        if e[0] != 'be': continue
        _, _, x, y, z, mv, d, isx, src = e; f = D[d]; q = (x, y, z)
        if not src: s = f if isx else neg(f); B.append((add(q, s, -1), s))
        elif not isx and 'piston' in mv: pulls.append((q, neg(f)))
    return B, pulls
def world(t): return {tuple(b[:3]): b[3] for b in t['blocks'] if b[3] != 'air'}
def isreal(n): return bool(n) and not n.startswith('piston_head')   # a moving cell counts (it carries a block)
def bare(W, q, s):
    if isreal(W.get(add(q, s, -1))): return False
    if W.get(q) in STICKY: return False
    return not any(W.get(add(q, d)) in STICKY for d in D.values())
def main(root):
    gaps, how, bad = Counter(), Counter(), []
    for tr in sorted(glob.glob(os.path.join(root, '*', 'trace.json'))):
        try: T = json.load(open(tr))['ticks']
        except Exception: continue
        M = [moved(t) for t in T]; W = [world(t) for t in T]
        for t in range(1, len(T)):
            B, pulls = M[t]
            for q, s in B:
                if not bare(W[t - 1], q, s): continue
                pulled = (add(q, s, 2), s) in set(pulls)
                how['pull' if pulled else 'other'] += 1
                if not pulled: bad.append(('bare-rear moved, not by a pull', tr, t, q, s)); continue
                q1 = add(q, s)
                for u in range(t + 1, len(T)):
                    if (q1, s) in set(M[u][0]):
                        if not bare(W[u - 1], q1, s): break
                        side = any(src == add(q, s, 2) and (m[0] * s[0] + m[1] * s[1] + m[2] * s[2]) == 0
                                   for w in range(t + 1, u) for src, m in M[w][0])
                        gaps[u - t] += 1
                        if u - t < 6 and not side: bad.append(('gap < 6, no sideways', tr, t, u, q, s))
                        break
    print('bare-rear moves:', dict(how)); print('gaps:', dict(sorted(gaps.items())))
    print('violations:', len(bad)); [print(*b) for b in bad[:12]]
if __name__ == '__main__': main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), '..', 'cases'))
