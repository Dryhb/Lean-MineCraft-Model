# bounds: units per block-tick. s=speed (l1 blocks/tick), b/s=20 s.
from math import sqrt
from fractions import Fraction as F
def solve_mu(c):  # mu >= c*s  ; s(13-12mu) <= 4(1-mu)  -> s(13-12c s) <= 4(1-c s)
    # 12c s^2 -(13+4c)s +4 >=0  smaller root
    A=12*c;B=-(13+4*c);Cc=4
    return (-B-sqrt(B*B-4*A*Cc))/(2*A)
print("MyrenBound",20*4/13)
for name,c in [("idea2 K=11 a<=K mu",1/(12*11)),("idea2 K=10",1/120),("EB K=11 a<=K/3 mu",1/44),("EB K=10",1/40),
               ("EB K=10 axis, cons E=5",1/(12*5)),("EB K=22 (A1 pulls too)",1/88),("EB K=11 with pulls x2",1/22)]:
    s=solve_mu(c);print(f"{name:32s} c={c:.5f} s={s:.6f} b/s={20*s:.4f} mu={c*s:.5f}")
# pull-only LP: slime-rooted acts a1<=mu/3 move 12, other acts move 1. pistons: 3a+3 pi s <= pi (b=0), s=12 a1 + a0
import itertools
best=0
N=2000
for i in range(1,N):
  mu=i/N*0.3; pi=1-mu
  a1=mu/3
  # choose total acts a >= a1 ; s=12 a1+(a-a1) ; piston time: 3a+3*pi*s<=pi ; block time: 3s+3a<=1
  # maximize s: a as a function: s=11a1+a ; 3a+3pi(11a1+a)<=pi -> a<= (pi-33 pi a1)/(3+3pi)
  for a1x in [a1, a1*0.5, a1*0.25, 0]:
    a=(pi-33*pi*a1x)/(3+3*pi) if a1x*1>=0 else 0
    a=max(a,a1x)
    s=11*a1x+a
    # also need acts using at most 12: fine; block time:
    if 3*s+3*a>1+1e-12: 
        a=(1-3*s)/3; 
    best=max(best,min(s,12*a1x+(a-a1x) if a>=a1x else 0))
print("pull-only (rough) best s",best)
