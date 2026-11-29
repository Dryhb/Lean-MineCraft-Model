# Exact re-implementation of State.lean signalAt/hasSignal/pistonSignal and Block.lean signal/directSignal/conductor.
# Cells: dict pos->block, block in {'obs:f','rb','cond','piston:f',...}. Dirs order D,U,N,S,W,E.
import itertools
D=[(0,-1,0),(0,1,0),(0,0,-1),(0,0,1),(-1,0,0),(1,0,0)]  # D,U,N,S,W,E
DN='DUNSWE'
def rel(p,d): return tuple(a+b for a,b in zip(p,D[d]))
def sig(b,d):
    if b is None: return 0
    if b[0]=='obs': return 15 if b[1]==d else 0
    if b[0]=='rb': return 15
    return 0
def dsig(b,d):
    if b is not None and b[0]=='obs': return 15 if b[1]==d else 0
    return 0
def cond(b): return b is not None and b[0]=='cond'
def dirto(w,p): return max([0]+[dsig(w.get(rel(p,d)),d) for d in range(6)])
def signalAt(w,p,d):
    b=w.get(p); return max(sig(b,d),dirto(w,p)) if cond(b) else sig(b,d)
def has(w,p,d): return signalAt(w,p,d)>0
def pistonSignal(w,p,f):
    up=rel(p,1)
    return (any(d!=f and has(w,rel(p,d),d) for d in range(6)) or has(w,p,0)
            or any(d!=0 and has(w,rel(up,d),d) for d in range(6)))
R=3
cells=[c for c in itertools.product(range(-R,R+1),repeat=3)]
def count(src,cset):
    w={(0,0,0):src}
    for c in cset: w[c]=('cond',)
    n=0;pos=[]
    for p in cells:
        if p in w: continue
        if any(pistonSignal(w,p,f) for f in range(6)): n+=1;pos.append(p)
    return n,pos
best={}
# powered set is monotone in conductors only through directSignalTo; conductors adjacent to observer back matter,
# so try all subsets of the 6 neighbours of O (others cannot carry signal: conductors don't relay) -- plus control: random far ones
nb=[rel((0,0,0),d) for d in range(6)]
for name,srcs in (('observer',[('obs',f) for f in range(6)]),('redstone',[('rb',)])):
    res=[]
    for s in srcs:
        for k in range(0,7):
            for cs in itertools.combinations(nb,k):
                n,pos=count(s,cs); res.append((n,s,cs,pos))
    res.sort(key=lambda r:-r[0]); print(name,'K =',res[0][0],res[0][1],res[0][2]);
    print(' positions',sorted(res[0][3]))
    print(' by facing:',{DN[s[1]] if len(s)>1 else '-':max(r[0] for r in res if r[1]==s) for s in srcs})
