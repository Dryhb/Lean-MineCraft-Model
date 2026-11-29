# Exact check of the certificate (totals over N ticks, m = moves per block, all blocks equal; O(1) terms dropped).
# Each constraint written as  lhs - rhs <= 0.
from sympy import symbols, Rational as R, expand, simplify
nP,MR,MS,MO,N,m,a1,a2s,a2n,o = symbols('nP MR MS MO N m a1 a2s a2n o', nonnegative=True)
C = nP+MR+MS+MO; A = a1+a2s+a2n
T  = 3*nP*m + 3*A - nP*N                 # piston time: 3/move, 3/act (pull busy >= 3 even if same-tick)
Cp = A - o + 9*MR*m - 3*MR*N             # pass lemma, 9 non-back offsets, cutters = redstone blocks only
O2 = o - (a2s+a2n)                       # back-face (own-row) cuts only cut pulls, one cut per pull
S  = a2s - MS*N/6                        # a sticky start block is pulled <= once per 6 ticks (row-successor gap)
P  = C*m - (12*a1 + 12*a2s + a2n)        # push/pull limit; non-sticky start => 1 block
Fo = MO*(3*m - N)                        # other blocks: m <= N/3
Fs = MS*(54*m - 17*N)                    # sticky: m <= 17N/54 (from Myren 13m <= 4N)
comb = R(18,5)*T + R(6,5)*Cp + R(6,5)*O2 + R(6,5)*S + P + R(18,5)*Fo + R(1,5)*Fs
goal = R(1,5)*(59*C*m - 18*C*N)
print("comb - goal =", simplify(expand(comb - goal)))   # must be <= 0 termwise (nonneg vars)
