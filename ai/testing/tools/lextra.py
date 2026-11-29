import sys, random, itertools
from knumbers import *
from lnumbers import *
from lbound import reach, matching, initial_updates
def disjoint_subsets(C, minsize):
    out=[]
    def rec(i,S,used):
        if len(S)+len(C)-i < minsize: return
        if i==len(C):
            out.append(S[:]); return
        c=C[i]; cs=cells_of(c)
        if not (cs&used): S.append(c); rec(i+1,S,used|cs); S.pop()
        rec(i+1,S,used)
    rec(0,[],set()); return out
def pworld(f,cond):
    w={(0,0,0):('obs',f)}
    if cond: w[rel((0,0,0),OPP[f])]=('cond',)
    return w
mode=sys.argv[1]
if mode=='L2':   # exhaustive for E-only, both triggers
    for name,src,world in srcs():
        if name=='RS' or 'cond0' in name: pass
        if 'cond0' in name: continue
        trig=['g'] if name=='RS' else ['g','p']
        for t in trig:
            if t=='p':
                f=[k for k in VALS if world[(0,0,0)]==('obs',k)][0]
                w=pworld(f,1); s=src[:-1]+'p'; fr=rel((0,0,0),f)
            else: w=world; s=src; fr=None
            C=cands(w,['east'])
            subs=[S for S in disjoint_subsets(C,5) if (t=='g' or any(p==fr for p,_ in S))]
            if not subs: print(name,t,'none'); continue
            res,_=simulate([fmt(s,S) for S in subs]); m=max(res)
            print(name,'L2',t,'=',m,'of',len(subs),'sets',fmt(s,subs[res.index(m)]),flush=True)
else:  # L0/L1 with front-piston trigger for observers
    rng=random.Random(5)
    for f in VALS:
        w=pworld(f,1); fr=rel((0,0,0),f); name=f'OBS-{f}-cond1'; s=f'OBS:{L[f]}:1:p'
        for k,fs in {'L0':VALS,'L1':['west','east']}.items():
            C=cands(w,fs); fc=[c for c in C if c[0]==fr]
            if not fc: print(name,k,'no front cand'); continue
            bound=max(1+len(matching([c for c in C if not (cells_of(c)&cells_of(x))])) for x in fc)
            best=(0,None)
            for rnd in range(3):
                sets=[]
                for _ in range(40):
                    x=rng.choice(fc); S=rmatch([c for c in C if not (cells_of(c)&cells_of(x))],rng)+[x]; sets.append(S)
                res,_=simulate([fmt(s,S) for S in sets]); m=max(res)
                if m>best[0]: best=(m,sets[res.index(m)])
                if best[0]>=bound: break
            print(name,k,'p =',best[0],'bound',bound,fmt(s,best[1]),flush=True)
