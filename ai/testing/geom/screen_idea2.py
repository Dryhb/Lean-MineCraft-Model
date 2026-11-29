#!/usr/bin/env python3
"""Idea 2 screening v2 on test-bench traces (cases/*/trace.json).
Log 'be' entries: ['be', id, x, y, z, moved, dir, extending, source].
  extension pusher : source & extending & moved = head at arm a  -> pusher p = a - f, motion s = f
  pull pusher      : source & !extending & moved = piston at p    -> motion s = -f (only if it pulls something)
  pushed block     : non-source BE at dest d                      -> source q = d - s, s = f or -f
Reports (non-empty moves only):
  shadow  : violations of "p - s is not pushed along s during ticks t..t+2"
  idle    : how often the shadow cell p - s is a REAL block that is idle (not a pusher, not pushed, not moving) at
            ticks t, t+1, t+2  -> forced idle block-ticks per move (gain estimate)
  start   : lines (maximal runs of pushed blocks along s) whose contact is neither the pusher (ext: rear block at
            p + f; pull: front block from p + 2f) nor a slime/honey neighbour of some block in the line."""
import json, sys, os, glob
D = {'down': (0,-1,0), 'up': (0,1,0), 'north': (0,0,-1), 'south': (0,0,1), 'west': (-1,0,0), 'east': (1,0,0)}
add = lambda a, b, k=1: tuple(x + k * y for x, y in zip(a, b))
neg = lambda v: tuple(-c for c in v)
def moves(tick):
    ext, pull, B = [], [], []
    for e in tick.get('log', []):
        if e[0] != 'be': continue
        _, _, x, y, z, moved, d, isx, src = e; f = D[d]; q = (x, y, z)
        if src and isx and moved.startswith('piston_head'): ext.append((add(q, f, -1), f))
        elif src and not isx and 'piston' in moved: pull.append((q, neg(f), f))
        elif not src: s = f if isx else neg(f); B.append((add(q, s, -1), s))
    srcs = set(B)
    P = [(p, s, 'ext') for p, s in ext if (add(p, s), s) in srcs]                 # arm block pushed
    P += [(p, s, 'pull') for p, s, f in pull if (add(p, f, 2), s) in srcs]          # block at p+2f pulled
    return P, B
def real(tick): return {tuple(b[:3]): b[3] for b in tick['blocks'] if b[3] != 'air' and not b[3].startswith(('piston_head', 'moving_piston'))}
def main(root):
    tot = dict(moves=0, ext=0, pull=0, shadow=0, back_real=0, idle_ticks=0, lines=0, start_bad=0); ex = []
    for tr in sorted(glob.glob(os.path.join(root, '*', 'trace.json'))):
        try: T = json.load(open(tr))['ticks']
        except Exception: continue
        M = [moves(t) for t in T]; W = [real(t) for t in T]
        busy = [set(p for p, _, _ in P) | set(q for q, _ in B) | set(add(q, s) for q, s in B) for P, B in M]
        for t, (P, B) in enumerate(M):
            prev = W[t - 1] if t else W[0]
            for p, s, k in P:
                tot['moves'] += 1; tot[k] += 1; back = add(p, s, -1)
                win = range(t, min(t + 3, len(M)))
                if any((back, s) in set(M[u][1]) for u in win): tot['shadow'] += 1; ex.append(('shadow', tr, t, p, s))
                if back in prev:
                    tot['back_real'] += 1
                    tot['idle_ticks'] += sum(1 for u in win if back not in busy[u] and back in W[u])
            srcs = {(q, s) for q, s in B}
            exts = {(add(p, s), s) for p, s, k in P if k == 'ext'}
            pulls = {(add(p, s, -2), s) for p, s, k in P if k == 'pull'}   # p + 2f = p - 2s
            seen = set()
            for q, s in B:
                if (q, s) in seen: continue
                line = [q]; a = q
                while (add(a, s, -1), s) in srcs: a = add(a, s, -1); line.append(a)
                b = q
                while (add(b, s), s) in srcs: b = add(b, s); line.append(b)
                seen |= {(c, s) for c in line}; tot['lines'] += 1
                if (a, s) in exts or (b, s) in pulls: continue
                if any(prev.get(add(c, d)) in ('slime_block', 'honey_block') or prev.get(c) in ('slime_block', 'honey_block')
                       for c in line for d in D.values()): continue
                tot['start_bad'] += 1; ex.append(('start', tr, t, a, b, s))
    n = max(tot['moves'], 1)
    tot['idle_per_move'] = round(tot['idle_ticks'] / n, 3)
    tot['frac_back_real'] = round(tot['back_real'] / n, 3)
    print(json.dumps(tot)); [print(*e) for e in ex[:10]]
if __name__ == '__main__': main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), '..', 'cases'))
