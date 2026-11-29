# Abstract-but-geometric push model (2D, nonsticky pistons facing +-x,+-y, slime S, plain B).
# State: pieces (x,y,type,face,timer), heads (x,y,timer). Action at tick: piston p (timer 0) pushes line
# via a faithful copy of PistonStructureResolver (12 cap, slime branching, back-chain). Involved pieces and
# the head cell are locked 3 ticks (locked = immovable, cannot act). Max mean cycle of centroid-x speed.
import sys, itertools, random
from fractions import Fraction
D=[(1,0),(0,1),(-1,0),(0,-1)]
def resolve(P,H,pp,f,st=None):
    pos={(p[0],p[1]):p for p in P}; heads={(h[0],h[1]) for h in H}
    def push(c,d):  # pushable
        return c in pos and pos[c][4]==0 and c!=pp
    def air(c): return c not in pos and c not in heads
    def sticky(c): return c in pos and pos[c][2]=='S'
    def stick(a,b): return sticky(a) or sticky(b)
    tp=[]
    def line(start,d):
        if air(start): return True
        if start in heads or not push(start,d): return True
        if start==pp or start in tp: return True
        n=1
        if n+len(tp)>12: return False
        cur=start
        while sticky(cur):
            c=(start[0]-d[0]*n,start[1]-d[1]*n)
            if air(c) or not stick(cur,c) or not push(c,d) or c==pp: break
            cur=c; n+=1
            if n+len(tp)>12: return False
        added=0
        for i in range(n-1,-1,-1): tp.append((start[0]-d[0]*i,start[1]-d[1]*i)); added+=1
        i=1
        while True:
            c=(start[0]+d[0]*i,start[1]+d[1]*i)
            if c in tp:
                k=tp.index(c)
                if added: tp[:]=tp[:k]+tp[-added:]+tp[k:len(tp)-added]
                for j in range(0,min(len(tp),k+added)):
                    if sticky(tp[j]) and not branch(tp[j],d): return False
                return True
            if air(c): return True
            if c in heads or not push(c,d) or c==pp: return False
            if len(tp)>=12: return False
            tp.append(c); added+=1; i+=1
    def branch(c,d):
        for e in D:
            if e[0]*d[0]+e[1]*d[1]!=0 or e==d: continue
            if e[0]*d[0]+e[1]*d[1]!=0: continue
            nb=(c[0]+e[0],c[1]+e[1])
            if nb in pos and stick(nb,c) and not line(nb,d): return False
        return True
    if st is None: st=(pp[0]+f[0],pp[1]+f[1])
    if air(st): return None
    if st in heads or not push(st,f): return None
    if not line(st,f): return None
    # sideways branches only for d perpendicular: handled; also e==-d excluded by dot!=0 test
    return tp
def step(S,acts):
    P,H=S
    P=list(P);H=list(H)
    used=[]
    for pi in acts:
        mode=0
        if isinstance(pi,tuple): pi,mode=pi
        p=P[pi]
        if p[2] not in 'PT' or p[4]>0: return None
        f=D[p[3]]; pp=(p[0],p[1])
        if mode==0: tp=resolve(P,H,pp,f)
        else:
            mid=(pp[0]+f[0],pp[1]+f[1]); st=(pp[0]+2*f[0],pp[1]+2*f[1])
            if any((q[0],q[1])==mid for q in P) or any((h[0],h[1])==mid for h in H): return None
            tp=resolve(P,H,pp,(-f[0],-f[1]),st)
        if not tp: return None
        if mode==1: f=(-f[0],-f[1])
        idx={(q[0],q[1]):i for i,q in enumerate(P)}
        mv=[idx[c] for c in tp]
        newp=P[:]
        for i in mv:
            q=P[i]; newp[i]=(q[0]+f[0],q[1]+f[1],q[2],q[3],3)
        newp[pi]=newp[pi][:4]+(3,)
        P=newp
        if mode==0: H.append((pp[0]+f[0],pp[1]+f[1],3))
    return (P,H)
def norm(P,H):
    mx=min(p[0] for p in P); my=min(p[1] for p in P)
    return (tuple(sorted((p[0]-mx,p[1]-my)+p[2:] for p in P)),tuple(sorted((h[0]-mx,h[1]-my,h[2]) for h in H))),mx
def tick(S):
    P,H=S
    return ([p[:4]+(max(0,p[4]-1),) for p in P],[(h[0],h[1],h[2]-1) for h in H if h[2]>1])
def succ(S,W,Hh):
    P,H=S; P=list(P)
    pis=[(i,m) for i,p in enumerate(P) if p[2] in 'PT' and p[4]==0 for m in ((0,1) if p[2]=='T' else (0,))]
    out={}
    for r in range(len(pis)+1):
        for sub in itertools.combinations(pis,r):
            if len({a[0] for a in sub})<r: continue
            R=(list(P),list(H)) if r==0 else step((P,list(H)),sub)
            if R is None: continue
            sx=sum(p[0] for p in R[0])
            R=tick(R)
            ns,sh=norm(*R)
            xs=[p[0]-sh for p in R[0]];ys=[p[1] for p in R[0]]
            n,_=norm(*R)
            if max(p[0] for p in n[0])>=W or max(p[1] for p in n[0])>=Hh: continue
            # reward: change of sum x (pre-normalisation) vs current
            rew=sx-sum(p[0] for p in P)
            out[(n,r>0 and sub)]=None if False else (n,rew)
    return out
def best(init,W,Hh,iters=400):
    seen={};stack=[]
    s0,_=norm(*init); 
    seen[s0]=None;stack=[s0];adj={}
    while stack:
        s=stack.pop()
        a={}
        for k,(n,rew) in succ((list(s[0]),list(s[1])),W,Hh).items():
            if n not in a or a[n]<rew: a[n]=rew
        adj[s]=a
        for n in a:
            if n not in seen: seen[n]=1; stack.append(n)
        if len(seen)>60000: return None,len(seen)
    # value iteration: V_k(s)=max over edges; reward counted as sum x change; normalisation shift adds N per unit
    # reward of normalised edge = rew - N*shift  (shift of origin); we need true Δsum_x: sx measured pre-normalisation
    return adj,len(seen)
