#!/usr/bin/env python3
"""run_scenarios.py: named behaviour scenarios (tests/scenarios/<name>/start.txt, trigger.txt, expect.txt).
Each runs on the C engine AND on the real 1.15.2 code (oracle WSim, ONE batch JVM for all); the traces must be identical and match expect.txt.
expect.txt lines (the header comment of start.txt explains the scenario): `<tick> <x> <y> <z> <state>` the cell has exactly that state (`air` = no block);
`<tick> entities <n>` n live entities at that tick; `<tick> entity <type> <n>` n entities of that type. Env ORACLE_ONLY=1: expectations on the Java trace alone;
env SHOW=1: print the Java trace's changed cells per tick (to write an expect.txt)."""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); MODEL = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import wsim_check as W
ORACLE_ONLY = os.environ.get('ORACLE_ONLY') == '1'
names = sorted(os.listdir(os.path.join(HERE, 'scenarios')))
tmp = tempfile.mkdtemp(prefix='scen_')
lines, tmax = [], {}
for n in names:
    d = os.path.join(HERE, 'scenarios', n)
    ex = [l.split() for l in open(os.path.join(d, 'expect.txt'))] if os.path.exists(os.path.join(d, 'expect.txt')) else []
    tmax[n] = max([int(e[0]) for e in ex] + [3]) + 1
    lines.append('%s/start.txt %s/trigger.txt %d %s/%s.java' % (d, d, tmax[n], tmp, n))
bl = os.path.join(tmp, 'batch.txt'); open(bl, 'w').write('\n'.join(lines) + '\n')
r = subprocess.run(['nice', '-n', '19', os.path.join(MODEL, 'oracle', 'run.sh'), 'WSim', '--batch', bl], capture_output=True, text=True)
if r.returncode: print(r.stderr[-2000:]); sys.exit(1)
bad = 0
for n in names:
    d = os.path.join(HERE, 'scenarios', n)
    jr = W.parse_trace(open('%s/%s.java' % (tmp, n)).read())
    msg = []
    if not ORACLE_ONLY:
        p = subprocess.run([os.path.join(MODEL, 'c', 'umcases'), d + '/start.txt', d + '/trigger.txt', str(tmax[n])], capture_output=True, text=True)
        cr = W.parse_trace(p.stdout)
        cmp = W.compare(cr, jr)
        if cmp: msg.append('C and Java differ: ' + cmp[:300])
    ticks = {t['t']: t for _, ts in jr for t in ts}
    if os.environ.get('SHOW'):
        prev = set()
        for k in sorted(ticks):
            cur = set(map(tuple, ticks[k]['blocks']))
            print(n, 't=%d' % k, 'new:', sorted(cur - prev), 'gone:', sorted(prev - cur), 'ents:', [(e[1], e[2:5]) for e in ticks[k].get('entities', [])])
            prev = cur
    for l in (l.split() for l in open(os.path.join(d, 'expect.txt')) if l.strip() and not l.startswith('#')) if os.path.exists(os.path.join(d, 'expect.txt')) else []:
        t = ticks.get(int(l[0]))
        if t is None: msg.append('no tick ' + l[0]); continue
        if l[1] == 'entities':
            if len(t.get('entities', [])) != int(l[2]): msg.append('t=%s entities %d != %s' % (l[0], len(t.get('entities', [])), l[2]))
        elif l[1] == 'entity':
            c = sum(1 for e in t.get('entities', []) if e[1] == l[2])
            if c != int(l[3]): msg.append('t=%s %s x%d != %s' % (l[0], l[2], c, l[3]))
        else:
            cells = {'%d %d %d' % tuple(b[:3]): b[3] for b in t['blocks']}
            got = cells.get(' '.join(l[1:4]), 'air')
            if got != l[4]: msg.append('t=%s %s: %s != %s' % (l[0], ' '.join(l[1:4]), got, l[4]))
    print('%-14s %s %s' % (n, 'FAIL' if msg else 'OK  ', '; '.join(msg)))
    bad += bool(msg)
print('%d scenarios, %d failed' % (len(names), bad))
import shutil; shutil.rmtree(tmp, ignore_errors=True)
sys.exit(1 if bad else 0)
