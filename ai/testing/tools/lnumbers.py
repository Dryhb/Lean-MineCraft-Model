#!/usr/bin/env python3
"""L numbers: max pistons simultaneously extended after the source turns on, with the Lean engine
(testing/tools/LSim.lean) as ground truth.  Search = randomized greedy + hill climbing over powered
candidates (from knumbers.py) with disjoint base/head cells.  usage: lnumbers.py [seed] [rounds]"""
import sys, random, subprocess, os
sys.path.insert(0, os.path.dirname(__file__))
from knumbers import D, VALS, OPP, rel, make, cells, R
LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean')
L = {'down':'D','up':'U','north':'N','south':'S','west':'W','east':'E'}
def simulate(lines):
    inp = '\n'.join(lines) + '\n'
    cmd = ['systemd-run','--user','--scope','-q','-p','MemoryMax=16G','-p','MemorySwapMax=0','timeout','900',
           'lake','env','lean','--run','../testing/tools/LSim.lean']
    out = subprocess.run(cmd, input=inp, capture_output=True, text=True, cwd=LEAN).stdout.strip().split('\n')
    assert len(out)==len(lines), out[:3]
    return [int(o.split()[0]) for o in out], out
def fmt(src, S):
    return src + ' | ' + ' | '.join(f'{p[0]},{p[1]},{p[2]} {L[f]}' for p,f in sorted(S))
def cands(world, facings):
    ps = make(world); c=[]
    for p in cells(R):
        if p in world: continue
        for f in facings:
            if rel(p,f) not in world and ps(p,f): c.append((p,f))
    return c
def cells_of(pf): p,f=pf; return {p, rel(p,f)}
def add(S, c):
    used=cells_of(c)
    S=[s for s in S if not (cells_of(s)&used)]
    return S+[c]
def rmatch(C, rng, force=None):
    """random maximum matching (shuffled augmenting); force = domino that must be included"""
    C=C[:]; rng.shuffle(C)
    adj={}
    for p,f in C:
        q=rel(p,f); a,b=(p,q) if sum(p)%2==0 else (q,p)
        adj.setdefault(a,{})[b]=(p,f)
    keys=list(adj); rng.shuffle(keys)
    match={}
    def aug(u,seen):
        vs=list(adj[u]); rng.shuffle(vs)
        for v in vs:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v],seen): match[v]=u; return True
        return False
    for u in keys: aug(u,set())
    return [adj[u][v] for v,u in match.items()]
def search(src, world, facings, rng, rounds, bound):
    C = cands(world, facings)
    best=(0,[])
    for r in range(rounds):
        sets=[]
        for _ in range(40):
            S=rmatch(C,rng)
            if sorted(S) not in [sorted(x) for x in sets]: sets.append(S)
        res,_=simulate([fmt(src,S) for S in sets])
        i=max(range(len(sets)),key=lambda i:res[i])
        if res[i]>best[0]: best=(res[i],sets[i])
        print(f'  round {r}: best {best[0]} (bound {bound})',flush=True)
        if best[0]>=bound: break
        # hill climb from best with add/remove moves
        S=best[1]; cur=best[0]; improved=True
        while improved:
            improved=False
            moves=[add(S,c) for c in C if c not in S]+[[s for s in S if s!=x] for x in S]
            res,_=simulate([fmt(src,M) for M in moves]); m=max(res)
            if m>cur: cur=m; S=moves[res.index(m)]; improved=True
        if cur>best[0]: best=(cur,S)
        if best[0]>=bound: break
    return best
def srcs():
    yield 'RS','RS',{(0,0,0):('rs',)}
    for f in VALS:
        for c in (0,1):
            w={(0,0,0):('obs',f), rel((0,0,0),f):('glass',)}
            if c: w[rel((0,0,0),OPP[f])]=('cond',)
            yield f'OBS-{f}-cond{c}', f'OBS:{L[f]}:{c}:g', w
if __name__=='__main__':
    from lbound import reach, matching
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
    rounds=int(sys.argv[2]) if len(sys.argv)>2 else 3
    only=sys.argv[3] if len(sys.argv)>3 else ''
    rng=random.Random(seed)
    for name,src,world in srcs():
        if (name.startswith('OBS') and 'cond0' in name) or only not in name: continue
        for k,fs in {'L0':VALS,'L1':['west','east'],'L2':['east']}.items():
            b=len(matching(reach(name,world,fs)))
            n,S=search(src,world,fs,rng,rounds,b)
            print(f'{name} {k} = {n} (bound {b})  {fmt(src,S)}',flush=True)
