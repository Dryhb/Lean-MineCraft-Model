#!/usr/bin/env python3
"""K numbers: max pistons one source can activate (rules mirror lean/UM/State.lean, Block.lean).
Pistons emit no signal and are not conductors, so signals depend only on source(+conductor).
A set of powered pistons is valid iff the cells {base, head} of all pistons are pairwise disjoint
(distinct bases, distinct heads, head != any base, head != source/conductor), i.e. a matching of dominoes;
the grid is bipartite so max matching is exact.  Box: radius R=4 (QC reach: source->nbr 1, conductor 2,
its nbr 3 (strong power on conductor), p.up 4; pistons beyond are never powered; asserted below).
Usage: knumbers.py [--lean OUTDIR]  (writes Lean cross-check files)"""
import sys, itertools
D = {'down':(0,-1,0),'up':(0,1,0),'north':(0,0,-1),'south':(0,0,1),'west':(-1,0,0),'east':(1,0,0)}
VALS = list(D)  # Direction.values order
OPP = {'down':'up','up':'down','north':'south','south':'north','west':'east','east':'west'}
def rel(p,d): return tuple(a+b for a,b in zip(p,D[d]))
R = 4

def make(world):  # world: pos -> ('rs',) | ('obs',f) | ('cond',)
    def get(p): return world.get(p)
    def signal(b,d):
        if b is None: return 0
        if b[0]=='rs': return 15
        if b[0]=='obs': return 15 if b[1]==d else 0
        return 0
    def direct(b,d):
        return 15 if b and b[0]=='obs' and b[1]==d else 0
    def directTo(p): return max([direct(get(rel(p,d)),d) for d in VALS])
    def signalAt(p,d):
        b=get(p)
        if b and b[0]=='cond': return max(signal(b,d),directTo(p))
        return signal(b,d)
    def has(p,d): return signalAt(rel(p,d),d)>0 if False else signalAt_nb(p,d)
    def signalAt_nb(p,d): return signalAt(p,d)>0
    # hasSignal s p d = signalAt s p d > 0   (p already the neighbour cell)
    def pistonSignal(p,f):
        hs=lambda q,d: signalAt(q,d)>0
        return (any(d!=f and hs(rel(p,d),d) for d in VALS) or hs(p,'down')
                or any(d!='down' and hs(rel(rel(p,'up'),d),d) for d in VALS))
    return pistonSignal

def cells(r):
    return [(x,y,z) for x in range(-r,r+1) for y in range(-r,r+1) for z in range(-r,r+1)]

def solve(world, facings):
    ps = make(world)
    cand=[]
    for p in cells(R):
        if p in world: continue
        for f in facings:
            if rel(p,f) in world: continue
            if ps(p,f): cand.append((p,f))
    # assertion: nothing powered at the box edge
    assert all(max(abs(c) for c in p)<=R-1 for p,f in cand), "box too small"
    # bipartite matching on dominoes
    adj={}
    for p,f in cand:
        q=rel(p,f)
        a,b=(p,q) if sum(p)%2==0 else (q,p)
        adj.setdefault(a,{})[b]=(p,f)
    match={}
    def aug(u,seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v],seen):
                match[v]=u; return True
        return False
    for u in adj: aug(u,set())
    sol=[adj[u][v] for v,u in match.items()]
    return len(sol), sol, cand

def configs():
    yield 'RS', {(0,0,0):('rs',)}
    for f in VALS:
        o={(0,0,0):('obs',f)}
        yield f'OBS-{f}', o
        o2=dict(o); o2[rel((0,0,0),OPP[f])]=('cond',)
        yield f'OBS-{f}+cond', o2

KS = {'K0':VALS,'K1':['west','east'],'K2':['east']}
if __name__=='__main__':
    lean = sys.argv[2] if len(sys.argv)>2 and sys.argv[1]=='--lean' else None
    best={}
    for name,world in configs():
        row=[]
        for k,fs in KS.items():
            n,sol,_=solve(world,fs)
            row.append(f'{k}={n}')
            key=(name.split('-')[0],k)
            if key not in best or n>best[key][0]: best[key]=(n,name,sol)
        print(f'{name:18}',*row)
    for (src,k),(n,name,sol) in sorted(best.items()):
        print(f'\n{src} {k} = {n}  ({name})  ',sorted(sol))
    if lean:
        import os; os.makedirs(lean,exist_ok=True)
        def bs(b): return {'rs':'.redstoneBlock','cond':'.sandstone'}.get(b[0]) or f'(.observer .{b[1]} true)'
        P=lambda p:f'(Pos.mk ({p[0]}) ({p[1]}) ({p[2]}))'
        out=['import UM.Tick','open UM','']
        for i,(name,world) in enumerate(configs()):
            cand=[]
            for p in cells(R):
                if p in world: continue
                for f in VALS:
                    if rel(p,f) not in world and make(world)(p,f): cand.append((p,f))
            wl=', '.join(f'({P(p)}, {bs(b)})' for p,b in world.items())
            out.append(f'def w{i} : St := St.ofList [{wl}]')
            out.append(f'def exp{i} : List (Pos × Dir) := [' + ', '.join(f'({P(p)}, .{f})' for p,f in cand)+']')
            out.append("def cells : List Pos := (List.range 9).flatMap fun (x:Nat) => (List.range 9).flatMap fun (y:Nat) => (List.range 9).map fun (z:Nat) => Pos.mk ((x:Int)-4) ((y:Int)-4) ((z:Int)-4)") if i==0 else None
            out.append(f'def got{i} : List (Pos × Dir) := cells.flatMap fun p => Dir.values.filterMap fun f => if (w{i}.get p == .air) && (w{i}.get (p.rel f) == .air) && w{i}.pistonSignal p f then some (p,f) else none')
            out.append(f'#eval s!"{name}: lean={{got{i}.length}} py={{exp{i}.length}} equal={{got{i} == exp{i}}}"')
        open(os.path.join(lean,'KCheck.lean'),'w').write('\n'.join(x for x in out if x)+'\n')
