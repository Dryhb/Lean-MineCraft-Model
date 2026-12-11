#!/usr/bin/env python3
"""wsim_check.py: compare the C engine (c/umcases) with the REAL 1.15.2 game code (oracle/WSim.java), tick by tick.

  python3 tests/wsim_check.py cases [ticks]            the ai/testing/cases (26.3-syntax start/trigger files; y + 100: 1.15 has no y < 0)
  python3 tests/wsim_check.py random N SEED [ticks]    N random scenarios; generator by env: (default) random cube, PISTON=1 piston-only, FLOOR=1 floor with
                                                       rails/walls/gates/leaves, HEAVY=1 more of those in the cube, ENTS=1 entities
  env ORACLE_ONLY=1   run the oracle alone and only check that the traces are sane (no C needed), print mechanics coverage
  env KEEP=1          keep the scenario files / traces in oracle/out/sc

Input syntax = the C driver's (drv_cases.c): `x y z block k=v...`, `entity ...`, triggers poke/pulse/fire/update/noauto.
Trace compare (the C and Java traces have the same JSON lines `RUN label` / {"t","oos","blocks","entities","log"}): t, oos, the sorted
block list and the entity list; doubles are compared as exact bits (Java prints Double.toString, C %.17g: both parse to the same double),
floats (yRot) as float bits. The "log" of the C (ghost log) and the oracle-only extras bes/ticks/events are ignored. A C line with
oos abort-oos / abort-box ends the comparison of that run (its tick is partial)."""
import json, re, os, random, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MODEL = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(MODEL, '..', '..', '..', '..'))
OUT = os.path.join(MODEL, 'oracle', 'out', 'sc')
UMC = os.environ.get('UMC') or os.path.join(MODEL, 'c', 'umcases')   # env UMC = another umcases binary (e.g. built in a scratch dir)
ORACLE_ONLY = os.environ.get('ORACLE_ONLY') == '1'
YOFF = 100
FACES = ['down', 'up', 'north', 'south', 'west', 'east']
HF = FACES[2:]
RS10 = ['north_south', 'east_west', 'ascending_east', 'ascending_west', 'ascending_north', 'ascending_south', 'south_east', 'south_west', 'north_west', 'north_east']
B = lambda rng, p=0.5: '1' if rng.random() < p else '0'


def shift(tokens, i):
    t = list(tokens); t[i] = str(int(t[i]) + YOFF); return t


def load_case(d):
    """-> (start_lines, trigger_lines) with y + YOFF"""
    st, tr = [], []
    for l in open(os.path.join(d, 'start.txt')):
        t = l.split()
        if not t or t[0].startswith('#'): continue
        st.append(' '.join(t if t[0] == 'entity' else shift(t, 1)))
    tf = os.path.join(d, 'trigger.txt')
    for l in (open(tf) if os.path.exists(tf) else []):
        t = l.split()
        if not t or t[0].startswith('#'): continue
        tr.append(' '.join(t if t[0] == 'noauto' else shift(t, 2)))
    return st, tr


def rand_block(rng, heavy=False):
    r = rng.random(); f = rng.choice(FACES); hf = rng.choice(HF)
    if heavy and r < 0.5:
        k = rng.random()
        if k < 0.45:
            t = rng.choice(['rail', 'powered_rail', 'activator_rail', 'detector_rail'])
            return t + ' shape=' + rng.choice(RS10 if t == 'rail' else RS10[:6]) + ('' if t == 'rail' else ' powered=' + B(rng))
        if k < 0.6: return 'cobblestone_wall up=%s north=%s east=%s south=%s west=%s' % ((B(rng),) + tuple(rng.choice(['none', 'low', 'tall']) for _ in range(4)))
        if k < 0.72: return 'oak_fence_gate facing=%s open=%s powered=%s in_wall=%s' % (hf, B(rng), B(rng), B(rng))
        if k < 0.85: return 'oak_leaves distance=%d persistent=%s' % (rng.randint(1, 7), B(rng))
        return 'oak_slab type=' + rng.choice(['top', 'bottom', 'double'])
    if r < 0.30: return None
    if r < 0.40: return 'slime_block'
    if r < 0.48: return 'sandstone'
    if r < 0.52: return 'glass'
    if r < 0.55: return 'obsidian'
    if r < 0.58: return 'cyan_glazed_terracotta facing=' + hf
    if r < 0.62: return 'redstone_block'
    if r < 0.72: return 'observer facing=%s powered=%s' % (f, B(rng, 0.1))
    if r < 0.86: return 'piston sticky=%s facing=%s extended=%s' % (B(rng), f, B(rng, 0.1))
    if r < 0.89: return 'note_block instrument=%s note=%d powered=%s' % (rng.choice(['harp', 'basedrum', 'hat', 'bass']), rng.randrange(25), B(rng, 0.2))
    if r < 0.93: return 'redstone_lamp lit=' + B(rng)
    if r < 0.95: return 'iron_trapdoor facing=%s half=%s open=%s powered=%s' % (hf, rng.choice(['top', 'bottom']), B(rng), B(rng, 0.2))
    if r < 0.96: return 'piston_head sticky=%s facing=%s short=0' % (B(rng), f)
    if r < 0.97: return 'honey_block'
    if r < 0.98: return rng.choice(['tnt', 'sand', 'anvil facing=' + hf, 'dead_tube_coral_fan'])
    return 'glass'


def trig_lines(rng, rngx, rngy, rngz, n, y0=0):
    trig = []
    for _ in range(rng.randint(1, n)):
        x, y, z = rngx(), rngy(), rngz()
        k = rng.random()
        if k < 0.4: trig.append('poke %d %d %d redstone_block' % (x, y, z))
        elif k < 0.55: trig.append('poke %d %d %d air' % (x, y, z))
        elif k < 0.7: trig.append('pulse %d %d %d' % (x, y, z))
        elif k < 0.9: trig.append('fire %d %d %d' % (x, y, z))
        else: trig.append('update %d %d %d' % (x, y, z))
    return trig


def random_scenario(rng, heavy=False):
    n = rng.choice([3, 4, 5]); start = []
    for x in range(n):
        for y in range(n):
            for z in range(n):
                b = rand_block(rng, heavy)
                if b: start.append('%d %d %d %s' % (x, y + YOFF, z, b))
    trig = trig_lines(rng, lambda: rng.randrange(-1, n + 1), lambda: rng.randrange(-1, n + 1) + YOFF, lambda: rng.randrange(-1, n + 1), 3)
    return start, trig


def piston_scenario(rng):
    """piston-only cube (pistons, slime, sandstone, glass, redstone block, observers, terracotta) + 1-3 triggers"""
    n = rng.choice([3, 4, 5]); start = []
    for x in range(n):
        for y in range(n):
            for z in range(n):
                r = rng.random(); f = rng.choice(FACES)
                b = (None if r < 0.35 else 'slime_block' if r < 0.45 else 'sandstone' if r < 0.55 else 'glass' if r < 0.6 else 'redstone_block' if r < 0.67
                     else 'observer facing=%s powered=0' % f if r < 0.75 else 'cyan_glazed_terracotta facing=' + rng.choice(HF) if r < 0.78
                     else 'piston sticky=%s facing=%s extended=0' % (B(rng), f))
                if b: start.append('%d %d %d %s' % (x, y + YOFF, z, b))
    trig = trig_lines(rng, lambda: rng.randrange(-1, n + 1), lambda: rng.randrange(-1, n + 1) + YOFF, lambda: rng.randrange(-1, n + 1), 3)
    return start, trig


def floor_scenario(rng):
    """sandstone floor, dense rails / walls / gates / leaves on it, redstone and pistons around"""
    W = rng.choice([4, 6, 8]); y0 = YOFF
    start = ['%d %d %d sandstone' % (x, y0, z) for x in range(W) for z in range(W) if rng.random() < 0.93]
    kind = rng.random()
    for x in range(W):
        for z in range(W):
            r = rng.random(); hf = rng.choice(HF)
            if kind < 0.6:   # rails
                if r < 0.55:
                    t = rng.choice(['powered_rail', 'powered_rail', 'activator_rail', 'detector_rail', 'rail', 'rail'])
                    b = t + ' shape=' + rng.choice(RS10[:2] if rng.random() < 0.7 else (RS10 if t == 'rail' else RS10[:6])) + ('' if t == 'rail' else ' powered=' + B(rng))
                elif r < 0.62: b = 'redstone_block'
                elif r < 0.7: b = 'sandstone'
                elif r < 0.78: b = 'piston sticky=%s facing=%s extended=0' % (B(rng), rng.choice(FACES))
                elif r < 0.82: b = 'observer facing=%s powered=0' % rng.choice(FACES)
                else: continue
            else:            # walls / gates / leaves
                if r < 0.3: b = 'cobblestone_wall up=%s north=%s east=%s south=%s west=%s' % ((B(rng),) + tuple(rng.choice(['none', 'low', 'tall']) for _ in range(4)))
                elif r < 0.45: b = 'oak_fence_gate facing=%s open=0 powered=0 in_wall=0' % hf
                elif r < 0.55: b = 'oak_leaves distance=%d persistent=%s' % (rng.randint(1, 7), B(rng))
                elif r < 0.65: b = 'piston sticky=%s facing=%s extended=0' % (B(rng), rng.choice(FACES))
                elif r < 0.7: b = 'redstone_block'
                elif r < 0.75: b = 'slime_block'
                elif r < 0.8: b = 'oak_slab type=' + rng.choice(['top', 'bottom'])
                else: continue
            start.append('%d %d %d %s' % (x, y0 + 1, z, b))
            if rng.random() < 0.15: start.append('%d %d %d %s' % (x, y0 + 2, z, rng.choice(['sandstone', 'redstone_block', 'rail shape=east_west', 'powered_rail shape=east_west powered=0'])))
    trig = []
    for _ in range(rng.randint(1, 4)):
        x, z = rng.randrange(-1, W + 1), rng.randrange(-1, W + 1); y = y0 + rng.choice([1, 1, 2, 0])
        k = rng.random()
        if k < 0.35: trig.append('poke %d %d %d redstone_block' % (x, y, z))
        elif k < 0.55: trig.append('poke %d %d %d air' % (x, y, z))
        elif k < 0.7: trig.append('pulse %d %d %d' % (x, y, z))
        elif k < 0.8: trig.append('poke %d %d %d %s shape=%s' % (x, y, z, rng.choice(['rail', 'detector_rail']), rng.choice(RS10[:2])) + (' powered=0' if False else ''))
        else: trig.append('update %d %d %d' % (x, y, z))
    return start, [t if 'detector_rail' not in t else t + ' powered=0' for t in trig]


ITEMS = ['stone', 'dirt', 'cobblestone', 'redstone', 'iron_ingot', 'ender_pearl', 'snowball', 'egg', 'bucket', 'diamond_sword', 'iron_shovel', 'saddle']
MAXS = {'diamond_sword': 1, 'iron_shovel': 1, 'saddle': 1, 'ender_pearl': 16, 'snowball': 16, 'egg': 16, 'bucket': 16}


def ent_scenario(rng):
    """floor scenario + entities: minecarts (all types), falling sand/anvil/blocks, primed TNT; blocks above that can fall / prime"""
    st, tr = floor_scenario(rng)
    W = max(int(l.split()[0]) for l in st if l.split()[1] == str(YOFF)) + 1
    y0 = YOFF; v = lambda a: '%.3f' % rng.uniform(-a, a)
    occ = set((int(l.split()[0]), int(l.split()[1]), int(l.split()[2])) for l in st if l.split()[0] != 'entity')
    for _ in range(rng.randint(1, 6)):
        x, z = rng.randrange(W) + rng.random(), rng.randrange(W) + rng.random()
        k = rng.random()
        if k < 0.45:
            t = rng.choice(['minecart', 'chest_minecart', 'hopper_minecart', 'furnace_minecart'])
            extra = ' yrot=%d flipped=%s onground=%s' % (rng.choice([0, 90, 180, -90, 45]), B(rng, 0.2), B(rng, 0.3))
            if t == 'furnace_minecart': extra += ' fuel=%d push=%s,%s' % (rng.choice([0, 40, 200]), v(1), v(1))
            if t in ('chest_minecart', 'hopper_minecart'):
                n = 27 if t == 'chest_minecart' else 5
                extra += ' slots=' + ','.join(('%s*%d' % (it, rng.randint(1, MAXS.get(it, 64)))) if rng.random() < 0.3 else '' for it in [rng.choice(ITEMS) for _ in range(n)])
            if t == 'hopper_minecart' and rng.random() < 0.3: extra += ' enabled=0'
            st.append('entity %s %.4f %.4f %.4f %s 0 %s%s' % (t, int(x) + 0.5, y0 + 1 + rng.choice([0.0625, 0.0, 0.5, 1.2]), int(z) + 0.5 if rng.random() < 0.6 else z, v(0.5), v(0.5), extra))
        elif k < 0.7:
            st.append('entity falling_block %.4f %.4f %.4f %s %s %s %s' % (x, y0 + rng.uniform(1.5, 4), z, rng.choice(['sand', 'sand', 'anvil facing=east']), v(0.2), v(0.3), v(0.2)))
        else:
            st.append('entity primed_tnt %.4f %.4f %.4f %s %s %s fuse=%d' % (x, y0 + rng.uniform(1, 3), z, v(0.3), v(0.3), v(0.3), rng.randint(20, 80)))
    for _ in range(rng.randint(0, 3)):
        x, z = rng.randrange(W), rng.randrange(W)
        b = rng.choice(['sand', 'tnt', 'slime_block', 'piston sticky=1 facing=up extended=0', 'piston sticky=0 facing=%s extended=0' % rng.choice(FACES)])
        if (x, y0 + 3, z) not in occ: st.append('%d %d %d %s' % (x, y0 + 3, z, b))
    return st, tr


# ------------------------------------------------------------------ trace parsing / compare
def parse_trace(text):
    """-> list of (label, [tick dicts]); JAVA-ERROR text raises"""
    if text.startswith('JAVA-ERROR'): raise RuntimeError(text[:600])
    runs, cur = [], None
    for l in text.splitlines():
        if l.startswith('RUN '): cur = (l[4:], []); runs.append(cur)
        elif l.startswith('{'): cur[1].append(json.loads(re.sub(r'(?<![\d.eE+-])-0(?=[,\]}])', '-0.0', l)))
    return runs


def bits(d):
    return struct.pack('<d', float(d)) if not isinstance(d, str) else d


def fbits(d):
    return struct.pack('<f', float(d))


def ent_key(e):
    """entity list item -> comparable: every double as raw bits, minecart yRot (a float) as float bits, ints / strings / bools as they are.
    Layouts (drv_cases.c printTick): falling_block [id,type,x,y,z,state,vx,vy,vz,time,onGround,fallDistance]; primed_tnt [id,type,x,y,z,vx,vy,vz,
    onGround,fallDistance,fuse]; minecarts [id,type,x,y,z,vx,vy,vz,onGround,fallDistance,yRot,flipped,{...}]."""
    t = e[1]
    if t == 'falling_block': dbl = {2, 3, 4, 6, 7, 8, 11}
    elif t == 'primed_tnt': dbl = {2, 3, 4, 5, 6, 7, 9}
    else: dbl = {2, 3, 4, 5, 6, 7, 9}
    out = []
    for i, x in enumerate(e):
        if i in dbl: out.append(bits(x))
        elif i == 10 and t.endswith('minecart'): out.append(fbits(x))
        elif isinstance(x, dict):
            out.append(json.dumps({k: ([bits(q).hex() for q in v] if k == 'push' else v) for k, v in x.items()}, sort_keys=True))
        else: out.append(x)
    return out


def tick_key(t):
    blocks = sorted(map(tuple, t['blocks']), key=lambda b: (b[1], b[2], b[0], b[3]))
    return (t['t'], t['oos'], blocks, [ent_key(e) for e in t.get('entities', [])])


def compare(cr, jr):
    """-> None or a description of the first difference; C tick lines from the first abort on are ignored"""
    if len(cr) != len(jr) and not (cr and len(cr) <= len(jr)): return 'run count C %d Java %d' % (len(cr), len(jr))
    for (cl, ct), (jl, jt) in zip(cr, jr):
        if cl != jl: return 'run label %r vs %r' % (cl, jl)
        for k, c in enumerate(ct):
            if c['oos'] is not None: return None
            if k >= len(jt): return 'Java trace too short'
            a, b = tick_key(c), tick_key(jt[k])
            if a != b:
                what = [n for n, x, y in zip(('t', 'oos', 'blocks', 'entities'), a, b) if x != y]
                det = ''
                if 'blocks' in what:
                    sa, sb = set(map(tuple, c['blocks'])), set(map(tuple, jt[k]['blocks']))
                    det = ' C-only %s Java-only %s' % (sorted(sa - sb)[:3], sorted(sb - sa)[:3])
                if 'entities' in what:
                    det += ' C-ent %s Java-ent %s' % (str(c.get('entities'))[:3000], str(jt[k].get('entities'))[:3000])
                return '%s: tick %d differs in %s.%s' % (cl, c['t'], '/'.join(what), det)
    return None


def coverage(runs):
    """mechanics seen in the Java traces: moving_piston blocks, falling_block / primed_tnt / minecart entities, cart movement"""
    cov = set()
    for lab, ticks in runs:
        first = {}
        for t in ticks:
            for b in t['blocks']:
                if b[3].startswith('moving_piston'): cov.add('piston-moves')
                if b[3] == 'piston_head[facing=%s,short=false,type=normal]' % 'up' or b[3].startswith('piston[extended=true'): cov.add('piston-extended')
            for e in t.get('entities', []):
                cov.add(e[1])
                if e[1] == 'primed_tnt' and e[10] < 80: cov.add('tnt-fuse-burns')
                if e[1].endswith('minecart'):
                    p = (e[2], e[3], e[4])
                    if e[0] in first and first[e[0]] != p: cov.add('minecart-moves')
                    first.setdefault(e[0], p)
            if ticks and t is ticks[-1] and not t.get('entities') and first: cov.add('entity-removed')
        if ticks and any(b[3] == 'sand' for b in ticks[-1]['blocks']) and ticks[0].get('entities') is None: pass
    return cov


def run_all(scen, ticks):
    os.makedirs(OUT, exist_ok=True)
    batch = []
    for i, (st, tr, lab) in enumerate(scen):
        base = os.path.join(OUT, 's%05d' % i)
        open(base + '.start', 'w').write('\n'.join(st) + '\n')
        open(base + '.trig', 'w').write('\n'.join(tr) + '\n')
        batch.append('%s.start %s.trig %d %s.java' % (base, base, ticks, base))
    bl = os.path.join(OUT, 'batch.txt'); open(bl, 'w').write('\n'.join(batch) + '\n')
    r = subprocess.run([os.path.join(MODEL, 'oracle', 'run.sh'), 'WSim', '--batch', bl], capture_output=True, text=True)
    if r.returncode: print(r.stderr[-2000:]); sys.exit(1)
    bad = errs = aborted = unsupported = 0; cov = {}; nsane = 0
    for i, (st, tr, lab) in enumerate(scen):
        base = os.path.join(OUT, 's%05d' % i)
        try: jr = parse_trace(open(base + '.java').read())
        except RuntimeError as e:
            errs += 1
            if errs <= 5: print('JAVA ERROR %s (%s):\n%s' % (base, lab, e))
            continue
        nsane += 1
        for c in coverage(jr): cov[c] = cov.get(c, 0) + 1
        if ORACLE_ONLY: continue
        p = subprocess.run([UMC, base + '.start', base + '.trig', str(ticks)], capture_output=True, text=True)
        if p.returncode in (2, 3): unsupported += 1; continue
        cr = parse_trace(p.stdout)
        if any(t['oos'] is not None for _, ts in cr for t in ts): aborted += 1
        d = compare(cr, jr)
        if d:
            bad += 1
            if bad <= 8: print('MISMATCH %s (%s): %s' % (base, lab, d))
    print('%d scenarios, %d Java errors, %d mismatches, %d C aborts, %d C-unsupported%s' % (len(scen), errs, bad, aborted, unsupported, ' (ORACLE_ONLY)' if ORACLE_ONLY else ''))
    print('coverage (scenarios with the mechanic):', ', '.join('%s %d' % kv for kv in sorted(cov.items())))
    if not os.environ.get('KEEP'):
        for f in os.listdir(OUT):
            if f.startswith('s0') or f == 'batch.txt': os.remove(os.path.join(OUT, f))
    return bad + errs


def main():
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    if a[0] == 'cases':
        ticks = int(a[1]) if len(a) > 1 else 60
        cd = os.path.join(ROOT, 'ai', 'testing', 'cases'); scen = []
        for c in sorted(os.listdir(cd)):
            if os.path.exists(os.path.join(cd, c, 'start.txt')):
                st, tr = load_case(os.path.join(cd, c)); scen.append((st, tr, 'case ' + c))
        print('cases: %d' % len(scen)); sys.exit(1 if run_all(scen, ticks) else 0)
    if a[0] == 'random':
        n, seed = int(a[1]), int(a[2]); ticks = int(a[3]) if len(a) > 3 else 30
        rng = random.Random(seed)
        gen = piston_scenario if os.environ.get('PISTON') == '1' else ent_scenario if os.environ.get('ENTS') == '1' else floor_scenario if os.environ.get('FLOOR') == '1' else (lambda r: random_scenario(r, os.environ.get('HEAVY') == '1'))
        scen = [gen(rng) + ('random %d' % i,) for i in range(n)]
        sys.exit(1 if run_all(scen, ticks) else 0)
    sys.exit(__doc__)


if __name__ == '__main__':
    main()
