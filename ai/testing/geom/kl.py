#!/usr/bin/env python3
"""K and L numbers re-expressed as queries on the geom framework.
  K(source, facings) = max pistons one source can POWER (static):   max_domino_packing(piston_candidates(...))
  L(source, facings) = max pistons SIMULTANEOUSLY EXTENDED after the source switches on: static bound
                       (matching over the update-reachable candidates) + engine-verified search.
usage: kl.py K | kl.py Lverify | kl.py L [rounds=3] [filter]"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
from search import *
import oracle

O = (0, 0, 0)
FAC = {'0': VALUES, '1': ['west', 'east'], '2': ['east']}     # K0/L0 all facings, K1/L1 W/E, K2/L2 E only
LET = {'D': 'down', 'U': 'up', 'N': 'north', 'S': 'south', 'W': 'west', 'E': 'east'}


def k_sources():
    yield 'RS', {O: RS}
    for f in VALUES:
        yield f'OBS-{f}', {O: Obs(f)}
        yield f'OBS-{f}+cond', {O: Obs(f), rel(O, OPP[f]): SAND}


def K(world, facings):
    """EXACT static K: pistons are neither signal sources nor conductors, so powered pistons are independent;
    a valid set = disjoint {base, head} dominoes (matching is exact on the bipartite cell grid)."""
    c = piston_candidates(world, cube(4), facings)
    assert all(max(map(abs, p)) <= 3 for p, _ in c), 'box too small'
    return max_domino_packing(c)


def l_sources():
    """(name, static world with the source ON, source-ON updates, builder of (world, triggers) from pistons)"""
    def rs(P): return dict(P), [('poke', O, RS)]
    yield 'RS', {O: RS}, neighbors_updated(O), rs
    for f in VALUES:
        fr, bh = rel(O, f), rel(O, OPP[f])
        st = {O: Obs(f), fr: GLASS, bh: SAND}                 # observer sees glass appear in front, conductor behind
        def build(P, f=f, fr=fr, bh=bh):
            w = dict(P); w[O] = Obs(f, False); w[bh] = SAND
            return w, [('poke', fr, GLASS)]
        yield f'OBS-{f}-cond1', st, observer_front_updates(O, f), build


def L_query(name, world, init, build, facings, ticks=6):
    pis = lambda S: {p: Piston(f) for p, f in S}
    cands = piston_candidates(world, cube(4), facings)
    return Query(name, cands, lambda S: build(pis(S)), ticks=ticks,
                 reach=lambda C: update_closure(C, init, piston_spread))


def parse_results(path):
    """lnumbers_results.txt: 21 lines 'src | x,y,z F | ...' in order (source x L0,L1,L2)"""
    out = []
    for line in open(path):
        parts = [x.strip() for x in line.split('|')]
        S = []
        for t in parts[1:]:
            pos, f = t.split(); S.append((tuple(map(int, pos.split(','))), LET[f]))
        out.append((parts[0], S))
    return out


def main():
    mode = sys.argv[1]
    here = os.path.dirname(os.path.abspath(__file__))
    res_file = os.path.join(here, '..', 'tools', 'lnumbers_results.txt')
    if mode == 'K':
        sys.path.insert(0, os.path.join(here, '..', 'tools'))
        import knumbers
        ok = True
        for name, world in k_sources():
            row = []
            for k, fs in FAC.items():
                n = len(K(world, fs)); old = knumbers.solve({p: ('rs',) if b == RS else ('cond',) if b == SAND else ('obs', b[1])
                                                             for p, b in world.items()}, fs)[0]
                row.append(f'K{k}={n}' + ('' if n == old else f'(!= old {old})')); ok &= n == old
            print(f'{name:18}', *row)
        print('K reproduces knumbers.py:', ok)
    elif mode == 'Lverify':
        # engine check of the stored optimum sets: count extended pistons, compare with the set size
        rows = parse_results(res_file); srcs = list(l_sources())[:]
        jobs = []; metas = []
        order = [s for s in srcs]
        for i, (src, S) in enumerate(rows):
            name, world, init, build = order[i // 3]
            jobs.append((*build({p: Piston(f) for p, f in S}), 6)); metas.append((name, i % 3, len(S)))
        for (name, k, n), tr in zip(metas, oracle.run_many(jobs)):
            print(f'{name:16} L{k} stored={n} engine_max={tr.max_extended()} oos={tr.oos}')
    elif mode == 'L':
        rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 3
        only = sys.argv[3] if len(sys.argv) > 3 else ''
        stored = parse_results(res_file); t0 = time.time(); allok = True
        for i, (name, world, init, build) in enumerate(l_sources()):
            if only not in name: continue
            for k, fs in FAC.items():
                q = L_query(name, world, init, build, fs)
                n, S, b = engine_search(q, rounds=rounds, log=lambda *a: None, seed=3)
                exp = len(stored[i * 3 + int(k)][1])
                tag = 'PROVEN optimal (= static bound)' if n >= b else f'static bound {b}'
                if n < b and k == '2':       # small pool (<= ~10 cands): close the gap exhaustively on the engine
                    m, _, ns = exhaustive_optimum(q, n + 1)
                    tag = f'PROVEN optimal (exhaustive: {ns} sets of size >{n}, best engine value {m})' if (m or 0) <= n else f'found better {m}'
                    n = max(n, m or 0)
                allok &= n >= exp
                print(f'{name:16} L{k} = {n}  [{tag}]  stored={exp}  {"OK" if n >= exp else "BELOW stored"}  t={time.time()-t0:.0f}s', flush=True)
        print('L reproduces lnumbers_results.txt:', allok)


if __name__ == '__main__':
    main()
