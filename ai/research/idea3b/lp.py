# Uniform LP for +x-only machines (all block moves are +x), rates per tick per block.
# vars: mu (non-piston fraction), am (acts whose off-edge = a non-piston MOVES, beta>=0),
#       ao (acts whose off-edge = static observer pulse end, beta>=1).
# (1) am + ao >= s/12                       nonempty acts push <= 12; every block moves s per tick
# (2) (1-mu)(1-3s) >= 3 am + 4 ao           piston time: moved 3s, pusher busy 3 (+1 if observer-off)
# (3) am <= Lp * mu * (1-3s)                PASS LEMMA: per mover X, attributions <= Lp * slack_X, slack_X = 1-3s
# (4) am <= K * s * mu                      old: one X-move depowers <= K pistons
# (5) ao <= E * mu                          observer pulse ends: <= rho per tick, <= K_O pistons each (E=K_O*rho)
# For fixed s this is an LP in (mu, am, ao); bisection on s; Farkas dual printed at s = s* + 1e-6.
import sys, numpy as np
from scipy.optimize import linprog
def feas(s, Lp, K, E):
    q = 1 - 3 * s
    # x = (mu, am, ao);  A_ub x <= b
    A = [[0, -1, -1], [q, 3, 4], [-Lp * q, 1, 0], [-K * s, 1, 0], [-E, 0, 1]]
    b = [-s / 12, q, 0, 0, 0]
    r = linprog(np.zeros(3), A_ub=A, b_ub=b, bounds=[(0, 1)] * 3, method='highs')
    return r.status == 0, A, b
def smax(Lp, K, E):
    lo, hi = 0.25, 1 / 3
    for _ in range(60):
        m = (lo + hi) / 2
        if feas(m, Lp, K, E)[0]: lo = m
        else: hi = m
    return lo
def farkas(s, Lp, K, E):
    ok, A, b = feas(s, Lp, K, E)
    A = np.array(A, float); b = np.array(b, float)
    # find y>=0 with y^T A >= 0 (componentwise, since x>=0 and x<=1 handled by adding bound rows), y^T b < 0
    Ab = np.vstack([A, np.eye(3)]); bb = np.concatenate([b, np.ones(3)])
    r = linprog(bb, A_ub=-Ab.T, b_ub=np.zeros(3), A_eq=None, bounds=[(0, None)] * len(bb), method='highs',
                options={}) if False else None
    r = linprog(bb, A_ub=-Ab.T, b_ub=np.zeros(3), bounds=[(0, 10)] * len(bb), method='highs')
    return r.x, r.fun
if __name__ == "__main__":
    print("Myren 4/13 = %.6f (%.4f b/s)" % (4 / 13, 80 / 13))
    for Lp, name in ((10 / 3, "Lp=10/3 (all facings)"), (3.0, "Lp=3 (+x facing only)"), (10.0, "Lp=10 (hand bound 1/slack-tick/boundary)")):
        for E in (5.5, 1e9):
            s = smax(Lp, 11, E)
            print("%-42s E=%-6g s*=%.6f  = %.4f b/s   closed form 12L/(39L+1)=%.6f" % (name, E, s, 20 * s, 12 * Lp / (39 * Lp + 1)))
    y, v = farkas(smax(10 / 3, 11, 1e9) + 1e-5, 10 / 3, 11, 1e9)
    print("Farkas multipliers (rows 1..5, bounds) at s*+1e-5:", np.round(y, 4), "y.b =", v)
