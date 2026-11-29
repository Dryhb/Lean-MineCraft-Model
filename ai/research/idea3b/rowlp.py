# Flow LP for ONE finite periodic row of n blocks moving +x (rates per 3-tick window).
# Line (i,e): pusher = block i (i=-1: external 'help' line started by a sticky drag at block e0=i+1),
# moves blocks i+1..e (e-i<=12). Gap g_j (between j,j+1) periodic => #lines with pusher j == #lines ending at j
# (+ interior help lines starting at j+1 also open gap j). Coverage: every block moved m times. Busy: F_j + m <= 1.
# help lines: start s (block s dragged from outside), end e; open gap s-1 (if s>0); limited total rate Hs (start 0) / Hi (interior).
import sys, numpy as np
from scipy.optimize import linprog
def solve(n, H0, Hi, cap=12):
    var = []  # (kind, a, e): kind 'p' pusher a moves a+1..e ; kind 'h' help start a moves a..e
    for i in range(n - 1):
        for e in range(i + 1, min(n - 1, i + cap) + 1): var.append(('p', i, e))
    for s in range(n):
        for e in range(s, min(n - 1, s + cap - 1) + 1): var.append(('h', s, e))
    V = len(var) + 1; im = len(var)  # last var = m
    A_eq = []; b_eq = []; A_ub = []; b_ub = []
    for j in range(n):  # coverage
        row = np.zeros(V)
        for k, (t, a, e) in enumerate(var):
            lo = a + 1 if t == 'p' else a
            if lo <= j <= e: row[k] = 1
        row[im] = -1; A_eq.append(row); b_eq.append(0)
    for j in range(n - 1):  # gap balance: opened at j  == closed at j
        row = np.zeros(V)
        for k, (t, a, e) in enumerate(var):
            if (t == 'p' and a == j) or (t == 'h' and a == j + 1): row[k] += 1
            if e == j: row[k] -= 1
        A_eq.append(row); b_eq.append(0)
    for j in range(n):  # busy: fires + moves <= 1 per window
        row = np.zeros(V)
        for k, (t, a, e) in enumerate(var):
            if t == 'p' and a == j: row[k] = 1
        row[im] = 1; A_ub.append(row); b_ub.append(1)
    r0 = np.zeros(V); ri = np.zeros(V)
    for k, (t, a, e) in enumerate(var):
        if t == 'h': (r0 if a == 0 else ri)[k] = 1
    A_ub += [r0, ri]; b_ub += [H0, Hi]
    c = np.zeros(V); c[im] = -1
    r = linprog(c, A_ub=np.array(A_ub), b_ub=b_ub, A_eq=np.array(A_eq), b_eq=b_eq, bounds=[(0, None)] * V, method='highs')
    return -r.fun / 3
if __name__ == "__main__":
    print("4/13 =", 4 / 13, " 1/6 =", 1 / 6)
    for n in (13, 26, 52, 104, 208):
        print(n, "rear-help<=1:", round(solve(n, 1, 0), 5), " rear<=1+interior<=1:", round(solve(n, 1, 1), 5),
              " interior<=n/13:", round(solve(n, 1, n / 13), 5), " interior<=n/26:", round(solve(n, 1, n / 26), 5), flush=True)
