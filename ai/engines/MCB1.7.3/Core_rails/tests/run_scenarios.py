#!/usr/bin/env python3
"""run_scenarios.py: named behaviour scenarios (tests/scenarios/<name>/start.txt, trigger.txt, expect.txt).
Each runs on the C engine AND on the real b1.7.3 code (oracle WSim); the traces must be identical and contain the expected lines.
expect.txt lines: `<tick> <text>`: some trace line of that tick starts with <text>; `!<tick> <text>`: no line does; `#` comments."""
import os, subprocess, sys
ORACLE_ONLY = os.environ.get('ORACLE_ONLY', '0') == '1'   # no C binary: check the expectations on the Java oracle trace alone
HERE = os.path.dirname(os.path.abspath(__file__)); MODEL = os.path.dirname(HERE)
bad = 0
names = sorted(os.listdir(os.path.join(HERE, 'scenarios')))
for name in names:
    d = os.path.join(HERE, 'scenarios', name)
    ex = [l.split(None, 1) for l in open(os.path.join(d, 'expect.txt')) if l.strip() and not l.startswith('#')]
    m = max(int(t.lstrip('!')) for t, _ in ex) + 1
    c = None if ORACLE_ONLY else subprocess.run([os.path.join(MODEL, 'c', 'umcases'), d + '/start.txt', d + '/trigger.txt', str(m)], capture_output=True, text=True).stdout
    j = subprocess.run([os.path.join(MODEL, 'oracle', 'run.sh'), 'WSim', d + '/start.txt', d + '/trigger.txt', str(m)], capture_output=True, text=True).stdout
    if c is None: c = j
    ticks = {}; cur = None
    for l in c.splitlines():
        if l.startswith('T '): cur = int(l[2:]); ticks[cur] = []
        elif cur is not None: ticks[cur].append(l)
    ok = c == j
    msg = [] if ok else ['C and Java traces differ']
    for t, txt in ex:
        txt = txt.strip(); neg = t.startswith('!'); k = int(t.lstrip('!'))
        hit = any(l.startswith(txt) for l in ticks.get(k, []))
        if hit == neg: ok = False; msg.append(('unexpected ' if neg else 'missing ') + 'tick %d: %s' % (k, txt))
    print('%-16s %s %s' % (name, 'OK  ' if ok else 'FAIL', '; '.join(msg)))
    bad += not ok
print('%d scenarios, %d failed' % (len(names), bad))
sys.exit(1 if bad else 0)
