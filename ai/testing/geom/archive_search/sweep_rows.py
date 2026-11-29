#!/usr/bin/env python3
"""Sweep slime-free row layouts (chars E e W w S .) of length LMIN..LMAX: fastest magic-power period per layout.
Writes rows_sweep_<tag>.txt (one line per layout with a period).  Usage: sweep_rows.py LMIN LMAX maxT beam tag [alphabet]"""
import itertools, sys, io, contextlib
import rows
lmin, lmax, maxT, beam, tag = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
alpha = sys.argv[6] if len(sys.argv) > 6 else 'EWS.'
out = open('rows_sweep_%s.txt' % tag, 'w'); best = None
for L in range(lmin, lmax + 1):
    for lay in map(''.join, itertools.product(alpha, repeat=L)):
        if lay[0] == '.' or lay[-1] == '.' or '..' in lay: continue
        if not any(c in lay for c in 'Ee') or not any(c in lay for c in 'Ww'): continue
        with contextlib.redirect_stdout(io.StringIO()):
            r = rows.search(lay, maxT, 1, beam)
        if r:
            out.write('%s speed=%.4f T=%d d=%d sched=%s\n' % (lay, r[0], r[1], r[2], [sorted(p) for p in r[3]])); out.flush()
            if best is None or r[0] > best[0]: best = (r[0], lay)
out.write('BEST %s\n' % (best,)); out.close()
