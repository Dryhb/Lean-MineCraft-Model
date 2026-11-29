import sys, itertools, time
from model_fixed import *
def run(W,Hh,N,types,cap=400000,K=240):
    cells=[(x,y) for x in range(W) for y in range(Hh)]
    adj={};
    def expand(s):
        a={}
        for k,(n,rew) in succ((list(s[0]),list(s[1])),W,Hh).items():
            if n not in a or a[n]<rew: a[n]=rew
        adj[s]=a
    stack=[]
    for cs in itertools.combinations(cells,N):
        for ts in itertools.product(types,repeat=N):
            P=[(c[0],c[1],t[0],t[1],0) for c,t in zip(cs,ts)]
            if not any(p[2] in 'PT' for p in P): continue
            s,_=norm(P,[])
            if s not in adj: adj[s]=None; stack.append(s)
    while stack:
        s=stack.pop(); expand(s)
        for n in adj[s]:
            if n not in adj: adj[n]=None; stack.append(n)
        if len(adj)>cap: return None
    S=list(adj); V={s:0 for s in S}; hist=[]
    for k in range(K):
        V={s:max([r+V[n] for n,r in adj[s].items()]+[-10**9]) for s in S}
        hist.append(max(V.values()))
    lam=(hist[-1]-hist[-81])/80/N
    return len(adj),lam,hist[-1]/K/N
if __name__=="__main__":
    W,Hh,N=map(int,sys.argv[1:4]); ty=sys.argv[4]
    types=[(t[0],int(t[1])) for t in ty.split(',')]  # e.g. P0,B0,S0,P1
    t=time.time(); r=run(W,Hh,N,types); print(sys.argv[1:],r,round(time.time()-t,1),flush=True)
