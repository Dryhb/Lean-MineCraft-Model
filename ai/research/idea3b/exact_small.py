# exact max-mean cycle (damped value iteration bounds) on the fixed idea3 state graph
import sys, itertools
from model_fixed import *
def graph(W,Hh,N,types,cap=400000):
    cells=[(x,y) for x in range(W) for y in range(Hh)]; adj={}; stack=[]
    for cs in itertools.combinations(cells,N):
        for ts in itertools.product(types,repeat=N):
            P=[(c[0],c[1],t[0],t[1],0) for c,t in zip(cs,ts)]
            if not any(p[2] in 'PT' for p in P): continue
            s,_=norm(P,[])
            if s not in adj: adj[s]=None; stack.append(s)
    while stack:
        s=stack.pop(); a={}
        for k,(n,rew) in succ((list(s[0]),list(s[1])),W,Hh).items():
            if n not in a or a[n]<rew: a[n]=rew
        adj[s]=a
        for n in a:
            if n not in adj: adj[n]=None; stack.append(n)
    return adj
W,Hh,N=map(int,sys.argv[1:4]); types=[(t[0],int(t[1])) for t in sys.argv[4].split(',')]
adj=graph(W,Hh,N,types); S=list(adj); V=dict.fromkeys(S,0.0)
for k in range(3000):
    Wv={s:0.5*V[s]+0.5*max([r+V[n] for n,r in adj[s].items()]+[-1e9]) for s in S}
    d=[2*(Wv[s]-V[s]) for s in S if adj[s]]; V=Wv
print(sys.argv[1:], "states",len(S),"max-mean speed in [%.6f, %.6f]"%(min(d)/N if False else max(d)/N - 0, max(d)/N), "  13/80=%.6f 1/6=%.6f"%(13/80,1/6))
