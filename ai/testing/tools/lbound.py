import sys
from knumbers import *
from lnumbers import srcs, cands, cells_of
def nb(c): return {rel(c,d) for d in VALS}
def initial_updates(name, world):
    if name=='RS': return nb((0,0,0))
    f=[k for k in VALS if world.get((0,0,0))==('obs',k)][0]
    op=rel((0,0,0),OPP[f])
    return {op}|{rel(op,d) for d in VALS if d!=f}
def matching(cs):
    adj={}
    for p,f in cs:
        q=rel(p,f); a,b=(p,q) if sum(p)%2==0 else (q,p)
        adj.setdefault(a,{})[b]=(p,f)
    match={}
    def aug(u,seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v],seen): match[v]=u; return True
        return False
    for u in adj: aug(u,set())
    return [adj[u][v] for v,u in match.items()]
def reach(name, world, fs):
    C=cands(world,fs); U=initial_updates(name,world); got=set()
    ch=True
    while ch:
        ch=False
        for (p,f) in C:
            if (p,f) not in got and p in U:
                got.add((p,f)); U|=nb(p)|nb(rel(p,f)); ch=True
    return sorted(got)
if __name__=='__main__':
    for name,src,world in srcs():
        if name.startswith('OBS') and 'cond0' in name: continue
        row=[]
        for k,fs in {'L0':VALS,'L1':['west','east'],'L2':['east']}.items():
            r=reach(name,world,fs); row.append(f'{k}<={len(matching(r))} (cands {len(r)}/{len(cands(world,fs))})')
        print(name,*row)
