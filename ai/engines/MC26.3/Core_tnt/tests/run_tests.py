#!/usr/bin/env python3
"""run_tests.py [UMCASES]: scenario tests of the Core_extended blocks and Core_entities entities (tests.json), run with the umcases driver.

Each test = start blocks + trigger lines (umtest syntax: `poke x y z block props`, `noauto`, ...), a tick, and the expected
cells at that tick ("air" = empty) and/or the expected oos marker. Expectations are derived BY HAND from the decompiled
Java (cited per test): they are [H] (not checked against the game yet), so a failure means the C and the hand reading
disagree, and either can be wrong. Optional "ent" entity checks (minecarts): {"t", "i", "f" (x y z vx vy vz or a key of
the minecart's type-specific dict: slots, signal, enabled, fuel; Core_tnt: fuse of a primed_tnt), "op" (< > == ~), "v"}. Exit 1 on any failure."""
import json, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
BIN = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'c', 'umcases')

def run(t):
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, 's.txt'), 'w').write('\n'.join(t['start']) + '\n')
        open(os.path.join(d, 't.txt'), 'w').write('\n'.join(t['trigger'] + ['noauto']) + '\n')
        out = subprocess.run([BIN, os.path.join(d, 's.txt'), os.path.join(d, 't.txt'), str(t['tick'])], capture_output=True, text=True).stdout
    ticks = [json.loads(l) for l in out.splitlines() if l.startswith('{')]
    return {x['t']: x for x in ticks}

fails = 0
tests = json.load(open(os.path.join(HERE, 'tests.json')))
for t in tests:
    ticks = run(t); last = ticks.get(t['tick']) or (ticks[max(ticks)] if ticks else None)
    errs = []
    if last is None: errs.append('no output')
    else:
        if t.get('oos') != last['oos']: errs.append(f"oos {last['oos']!r} at t={last['t']}, expected {t.get('oos')!r}")
        checks = [(t['tick'], last, t)] + [(int(k), ticks.get(int(k)), v) for k, v in t.get('at', {}).items()]
        for tk, x, c in checks:   # Core_entities: optional per-tick checks ("at") and the live entity count ("nent")
            if x is None: errs.append(f'no tick {tk}'); continue
            cells = {f'{a} {b} {z}': s for a, b, z, s in x['blocks']}
            for k, v in c.get('expect', {}).items():
                got = cells.get(k, 'air')
                if got != v: errs.append(f't={tk} {k}: {got} != {v}')
            if 'nent' in c and len(x.get('entities', [])) != c['nent']: errs.append(f"t={tk} entities {len(x.get('entities', []))} != {c['nent']}")
        for c in t.get('ent', []):   # Core_entities step 5: entity field checks {"t", "i" (index in the trace list), "f", "op", "v"}
            x = ticks.get(c['t'])
            if x is None or c['i'] >= len(x.get('entities', [])): errs.append(f"t={c['t']} no entity {c['i']}"); continue
            e = x['entities'][c['i']]
            idx = {'x': 2, 'y': 3, 'z': 4, 'vx': 5, 'vy': 6, 'vz': 7}
            got = e[idx[c['f']]] if c['f'] in idx else e[10] if (e[1] == 'primed_tnt' and c['f'] == 'fuse') else e[12].get(c['f'])
            op, v = c['op'], c['v']
            ok = (got < v) if op == '<' else (got > v) if op == '>' else (abs(got - v) <= 1e-9 * max(1.0, abs(v))) if op == '~' else (got == v)
            if not ok: errs.append(f"t={c['t']} entity {c['i']} {c['f']} = {got!r}, expected {op} {v!r}")
    fails += bool(errs)
    print(('FAIL ' if errs else 'ok   ') + t['name'] + (': ' + '; '.join(errs) if errs else ''))
print(f'{len(tests) - fails}/{len(tests)} scenario tests pass')
sys.exit(1 if fails else 0)
