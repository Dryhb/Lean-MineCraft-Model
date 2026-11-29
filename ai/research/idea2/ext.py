from enum import *
import itertools
exec(open('enum.py').read().split("best={}")[0])
def clean(src,cs):
    w={(0,0,0):src}
    for c in cs: w[c]=('cond',)
    n,pos=count(src,cs)
    bestn=0
    for k in range(len(pos),0,-1):
        for sub in itertools.combinations(pos,k):
            occ=set(sub)|set(w)
            ww=dict(w)
            for p in sub: ww[p]=('piston',)
            # each piston needs a facing with free front AND powered with that facing (other pistons are non-conductors, do not affect)
            ok=True
            for p in sub:
                if not any(rel(p,f) not in occ and pistonSignal(w,p,f) for f in range(6)): ok=False;break
            if ok: return k
    return 0
print('observer clean',clean(('obs',0),((0,1,0),)))
print('redstone clean',clean(('rb',),()))
