import sys, itertools
# relative-row game: X timer, pistons with (u, inv, ext, imm). Order: pistons sorted front->back, distinct x.
D=int(sys.argv[1]); NP=int(sys.argv[2]); WIN=eval(sys.argv[3]); W=int(sys.argv[4])  # reward W*cut - slack
def popts(s):
    u,inv,ext,imm=s
    o=[]
    # returns list of (moves, acts, retract, newstate_without_u)
    if ext:
        o.append((0,0,0,(0 if inv==0 else inv-1,1,0)))     # stay extended
        o.append((0,0,1,(0 if inv==0 else inv-1,0,2)))     # retract now
    else:
        o.append((0,0,0,(max(inv-1,0),0,max(imm-1,0))))  # idle
        if inv==0:
            o.append((0,1,0,(2,1,0)))                     # act, stay ext
            o.append((0,1,1,(2,0,2)))                     # act, retract now
            if imm==0: o.append((1,0,0,(2,0,0)))          # move (pushed)
    return o
from functools import lru_cache
def succ(S):
    xt=S[0]; ps=S[1:]
    res=[]
    for xm in ([0,1] if xt==0 else [0]):
        for ch in itertools.product(*[popts(p) for p in ps]):
            # order: ps sorted by u descending, distinct
            nu=[p[0]+c[0]-xm for p,c in zip(ps,ch)]
            ok=all(nu[i]>nu[i+1] for i in range(len(nu)-1))
            if not ok or any(abs(v)>D for v in nu): continue
            cut=0
            if xm:
                for p,c in zip(ps,ch):
                    if c[2] and (p[0] in WIN): cut+=1
            sl = 1 if (xt==0 and not xm) else 0
            nxt = 2 if xm else max(xt-1,0)
            NS=(nxt,)+tuple((v,)+c[3] for v,c in zip(nu,ch))
            res.append((NS, W*cut-sl))
    return res
# enumerate reachable-ish all states
pst=[(inv,ext,imm) for inv in range(3) for ext in range(2) for imm in range(3)]
states=[]
for xt in range(3):
    for us in itertools.combinations(range(D,-D-1,-1),NP):
        for qs in itertools.product(pst,repeat=NP):
            states.append((xt,)+tuple((u,)+q for u,q in zip(us,qs)))
idx={s:i for i,s in enumerate(states)}
E=[[(idx[t],w) for t,w in succ(s)] for s in states]
print("states",len(states),"edges",sum(map(len,E)))
V=[0]*len(states)
for it in range(2000):
    ch=0
    for i in range(len(states)):
        b=V[i]
        for j,w in E[i]:
            if w+V[j]>b: b=w+V[j]
        if b>V[i]: V[i]=b; ch=1
    if not ch: print("VALID potential, max",max(V),"iters",it); break
else: print("positive cycle likely; max V",max(V))
if len(sys.argv)>5 and __name__=="__main__":
    from collections import defaultdict
    g=defaultdict(set)
    for s,v in zip(states,V):
        g[(s[0],)+tuple(p[:1] for p in s[1:])].add(v)
    for k in sorted(g): print(k, sorted(g[k]))
    # print full table for selected
    if sys.argv[5]=='full':
        for s,v in zip(states,V): print(s,v)
