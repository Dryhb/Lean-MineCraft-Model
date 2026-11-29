# LP for +x-only machines with -x sticky pullers.  Rates per tick per block, q = 1-3s (slack of a mover).
# vars: muR (redstone blocks = the only cutters), muS (sticky non-cutters), a1 pushes, a2s pulls whose start
#       block is sticky (<=12 blocks), a2n pulls with a non-sticky start (exactly 1 block), o own-row cuts.
#  (P) 12 a1 + 12 a2s + a2n >= s                 every block moves s per tick; push/pull limit
#  (T) 3 a1 + c (a2s+a2n) <= (1-muR-muS) q       piston time (moves 3s, act busy 3 / pull busy c)
#  (C) a1+a2s+a2n <= 3 muR q + o                 pass lemma over the 9 pusher offsets
#  (O) o <= muR q/3,  o <= a2s+a2n               own-row (back face) offset, only pullers
#  (S) a2s <= r * muS                            a sticky start block is moved by each of its pulls
import numpy as np, sys
from scipy.optimize import linprog
from fractions import Fraction as F
def feas(s, c, r, stick=True):
    q = 1 - 3*s
    # x = muR, muS, a1, a2s, a2n, o
    A = [[0,0,-12,-12,-1,0],[q,q,3,c,c,0],[-3*q,0,1,1,1,-1],[-q/3,0,0,0,0,1],[0,0,0,-1,-1,1]]
    b = [-s, q, 0, 0, 0]
    if stick: A.append([0,-r,0,1,0,0]); b.append(0)
    else: A.append([0,0,0,0,1,0]); b.append(0)          # no stickiness rule: drop a2n
    return linprog(np.zeros(6), A_ub=A, b_ub=b, bounds=[(0,1)]*6, method='highs').status == 0
def smax(**k):
    lo, hi = 0.25, 1/3
    for _ in range(60):
        m = (lo+hi)/2
        lo, hi = (m, hi) if feas(m, **k) else (lo, m)
    return lo
print("18/59 =", 18/59, " 40/131 =", 40/131)
for c in (3, 10/3, 4):
    print("c=%.3f no-stick rule      s*=%.6f (%.4f b/s)" % (c, smax(c=c, r=1, stick=False), 20*smax(c=c, r=1, stick=False)))
    for r in (1/3, 0.30, 1/6, 0.1):
        s = smax(c=c, r=r); print("c=%.3f sticky start r=%.3f  s*=%.6f (%.4f b/s)" % (c, r, s, 20*s))
# variant: sticky blocks may also cut (e.g. a powered conductor slime with observers) -> merge muS into muR in (C),(O)
def feas2(s, c=3, r=1/6):
    q = 1-3*s
    A = [[0,0,-12,-12,-1,0],[q,q,3,c,c,0],[-3*q,-3*q,1,1,1,-1],[-q/3,-q/3,0,0,0,1],[0,0,0,-1,-1,1],[0,-r,0,1,0,0]]
    b = [-s,q,0,0,0,0]
    return linprog(np.zeros(6), A_ub=A, b_ub=b, bounds=[(0,1)]*6, method='highs').status == 0
lo, hi = 0.25, 1/3
for _ in range(60):
    mm = (lo+hi)/2; lo, hi = (mm, hi) if feas2(mm) else (lo, mm)
print("sticky blocks may cut, r=1/6: s*=%.6f (%.4f b/s)" % (lo, 20*lo))
