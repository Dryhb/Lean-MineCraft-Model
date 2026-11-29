from row import run
# steady-state speed of finite row + rear help: difference of two horizons
for n_runs in (2, 4, 8, 16, 32):
    cells = [i for i in range(14 * n_runs) if i % 14 != 13]
    T1, T2 = 39 * 200, 39 * 400
    a = run(cells, None, T1, False, True); b = run(cells, None, T2, False, True)
    n = len(cells); s = (b[0] * T2 - a[0] * T1) / (T2 - T1)
    print(n_runs, "C=", n, "steady speed %.5f" % s, "help pushes per tick per C %.5f" % ((b[3]-a[3])/(T2-T1)/n))
