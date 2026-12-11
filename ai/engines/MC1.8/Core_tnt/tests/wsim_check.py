#!/usr/bin/env python3
"""wsim_check.py: compare the C engine (c/umcases) with the REAL 1.8.9 game code (oracle/WSim.java) tick by tick.

  python3 tests/wsim_check.py cases [ticks]          the ai/testing/cases converted to 1.8.9 (y + 100). Cases that use a block that does not
                                                      exist in 1.8.9 (observer, cyan_glazed_terracotta, honey_block, coral), entities or the
                                                      observer trigger `fire` are skipped and listed.
  python3 tests/wsim_check.py random N SEED [ticks]  N random scenarios (1.8.9 blocks only: no observer / glazed terracotta / honey)
  ORACLE_ONLY=1 (any mode): run only the Java oracle, no C binary needed; reports JAVA-ERROR traces and simple sanity counters
                                                      (pistons extended, moving-piston TEs, entities that moved, falling blocks landed).

Both sides print the same canonical trace (blocks, tile entities, tickable TE list, pending ticks, entities); the traces must
be byte-identical. A C run that stops with 253/254 is compared up to its last complete tick. Scenario files and traces:
oracle/out/sc/ (git-ignored)."""
import os, random, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MODEL = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(MODEL, '..', '..', '..', '..'))
OUT = os.path.join(MODEL, 'oracle', 'out', 'sc')
UMC = os.path.join(MODEL, 'c', 'umcases')
YOFF = 100


def conv_line(t):
    """26.3 test-case block line tokens (name + k=v) -> 1.8.9 tokens, or None if the block does not exist in 1.8.9
    (observer, cyan_glazed_terracotta, honey_block, dead_tube_coral_fan: no 1.8.9 block)."""
    name, kv = t[0], dict(x.split('=', 1) for x in t[1:])
    b = lambda k: 'true' if kv.get(k, '0') in ('1', 'true') else 'false'
    if name in ('honey_block', 'dead_tube_coral_fan', 'observer', 'cyan_glazed_terracotta'): return None
    if name == 'slime_block': return ['slime']
    if name in ('sandstone', 'glass', 'redstone_block', 'obsidian', 'air', 'tnt', 'sand'): return [name]
    if name == 'note_block': return ['noteblock', 'note=' + kv.get('note', '0'), 'powered=' + ('1' if b('powered') == 'true' else '0')]
    if name == 'redstone_lamp': return ['lit_redstone_lamp' if b('lit') == 'true' else 'redstone_lamp']
    if name == 'piston': return ['sticky_piston' if b('sticky') == 'true' else 'piston', 'facing=' + kv['facing'], 'extended=' + b('extended')]
    if name == 'piston_head': return [name, 'facing=' + kv['facing'], 'short=' + b('short'), 'type=' + ('sticky' if b('sticky') == 'true' else 'normal')]
    if name == 'iron_trapdoor': return [name, 'facing=' + kv['facing'], 'half=' + kv['half'], 'open=' + b('open')]
    return None


def convert_case(d):
    """-> list of (start_lines, trigger_lines, label) or [] when a block is unsupported."""
    start = []
    for l in open(os.path.join(d, 'start.txt')):
        t = l.split()
        if not t or t[0].startswith('#'): continue
        if t[0] == 'entity': return []
        c = conv_line(t[3:])
        if c is None: return []
        start.append(' '.join([t[0], str(int(t[1]) + YOFF), t[2]] + c))
    trig, auto = [], True
    tf = os.path.join(d, 'trigger.txt')
    for l in (open(tf) if os.path.exists(tf) else []):
        t = l.split()
        if not t or t[0].startswith('#'): continue
        if t[0] == 'noauto': auto = False; continue
        p = [t[1], str(int(t[2]) + YOFF), t[3]]
        if t[0] == 'poke':
            c = conv_line(t[4:])
            if c is None: return []
            trig.append(' '.join(['poke'] + p + c))
        elif t[0] == 'fire': return []   # observer trigger: no observers in 1.8.9
        else: trig.append(' '.join([t[0]] + p))
    runs = []
    if trig or not auto: runs.append((start, trig, 'manual'))
    if not runs: runs.append((start, [], 'manual'))
    return runs


FACES = ['down', 'up', 'north', 'south', 'west', 'east']
RS10 = ['north_south', 'east_west', 'ascending_east', 'ascending_west', 'ascending_north', 'ascending_south', 'south_east', 'south_west', 'north_west', 'north_east']
M2 = os.environ.get('M2', '1') == '1'
ENT = os.environ.get('ENT', '0') == '1'
HEAVY = os.environ.get('HEAVY', '0') == '1'


def rand_block(rng):
    r = rng.random()
    if HEAVY and r < 0.5:
        k = rng.random(); hf = rng.choice(FACES[2:])
        if k < 0.45: return rng.choice(['rail shape=' + rng.choice(RS10), 'golden_rail powered=%s shape=%s' % (rng.choice(['true', 'false']), rng.choice(RS10[:6])),
                                         'activator_rail powered=%s shape=%s' % (rng.choice(['true', 'false']), rng.choice(RS10[:6])), 'detector_rail powered=%s shape=%s' % (rng.choice(['true', 'false']), rng.choice(RS10[:6]))])
        if k < 0.6: return 'cobblestone_wall'
        if k < 0.72: return 'fence_gate facing=%s open=%s powered=%s' % (hf, rng.choice(['true', 'false']), rng.choice(['true', 'false']))
        if k < 0.85: return rng.choice(['leaves', 'leaves check_decay=false', 'leaves check_decay=false decayable=false'])
        return rng.choice(['wooden_slab half=top', 'wooden_slab half=bottom', 'double_wooden_slab'])
    f = rng.choice(FACES); hf = rng.choice(FACES[2:])
    if r < 0.30: return None
    if r < 0.40: return 'slime'
    if r < 0.48: return 'sandstone'
    if r < 0.52: return 'glass'
    if r < 0.55: return 'obsidian'
    if r < 0.62: return 'redstone_block'
    if r < 0.72: return rng.choice(['sandstone', 'redstone_block', 'slime'])   # 1.12 had observers here
    if r < 0.86: return '%s facing=%s extended=%s' % (rng.choice(['piston', 'sticky_piston']), f, 'true' if rng.random() < 0.1 else 'false')
    if r < 0.89: return 'noteblock note=%d powered=%d' % (rng.randrange(25), rng.random() < 0.2)
    if r < 0.93: return rng.choice(['redstone_lamp', 'lit_redstone_lamp'])
    if r < 0.95: return 'iron_trapdoor facing=%s half=%s open=%s' % (hf, rng.choice(['top', 'bottom']), rng.choice(['true', 'false']))
    if r < 0.96: return 'piston_head facing=%s short=false type=%s' % (f, rng.choice(['normal', 'sticky']))
    if M2 and r < 0.97: return rng.choice(['cobblestone_wall', 'fence_gate facing=%s open=%s powered=%s' % (hf, rng.choice(['true', 'false']), rng.choice(['true', 'false']))])
    if M2 and r < 0.98: return rng.choice(['wooden_slab half=top', 'wooden_slab half=bottom', 'double_wooden_slab', 'leaves', 'leaves check_decay=false', 'obsidian'])
    if M2: return rng.choice(['rail shape=' + rng.choice(RS10), 'golden_rail shape=' + rng.choice(RS10[:6]), 'activator_rail powered=true shape=' + rng.choice(RS10[:6]),
                              'detector_rail shape=' + rng.choice(RS10[:6])] + (['tnt', 'sand', 'anvil'] if ENT else []))
    return 'glass'


def random_scenario(rng):
    n = rng.choice([3, 4, 5])
    start = []
    for x in range(n):
        for y in range(n):
            for z in range(n):
                b = rand_block(rng)
                if b: start.append('%d %d %d %s' % (x, y + YOFF, z, b))
    trig = []
    for _ in range(rng.randint(1, 3)):
        x, y, z = rng.randrange(-1, n + 1), rng.randrange(-1, n + 1) + YOFF, rng.randrange(-1, n + 1)
        k = rng.random()
        if k < 0.4: trig.append('poke %d %d %d redstone_block' % (x, y, z))
        elif k < 0.6: trig.append('poke %d %d %d air' % (x, y, z))
        elif k < 0.75: trig.append('pulse %d %d %d' % (x, y, z))
        elif k < 0.9: trig.append('poke %d %d %d redstone_block' % (x, y, z))   # 1.12: `fire` (observer trigger, dropped)
        else: trig.append('update %d %d %d' % (x, y, z))
    return start, trig


def floor_scenario(rng):
    """sandstone floor, dense rails / walls / gates / leaves on it, redstone and pistons around: rail logic, wall actual states."""
    W = rng.choice([4, 6, 8]); y0 = YOFF
    start = ['%d %d %d sandstone' % (x, y0, z) for x in range(W) for z in range(W) if rng.random() < 0.93]
    kind = rng.random()
    for x in range(W):
        for z in range(W):
            r = rng.random(); hf = rng.choice(FACES[2:])
            if kind < 0.6:   # rails
                if r < 0.55: b = rng.choice(['golden_rail', 'golden_rail', 'activator_rail', 'detector_rail', 'rail', 'rail']) + ' shape=' + rng.choice(RS10[:2] if rng.random() < 0.7 else RS10[:6])
                elif r < 0.62: b = 'redstone_block'
                elif r < 0.7: b = 'sandstone'
                elif r < 0.78: b = '%s facing=%s' % (rng.choice(['piston', 'sticky_piston']), rng.choice(FACES))
                elif r < 0.82: b = 'sandstone'   # 1.12: observer
                else: continue
            else:            # walls / gates / leaves
                if r < 0.3: b = 'cobblestone_wall'
                elif r < 0.45: b = 'fence_gate facing=%s' % hf
                elif r < 0.55: b = 'leaves'
                elif r < 0.65: b = '%s facing=%s' % (rng.choice(['piston', 'sticky_piston']), rng.choice(FACES))
                elif r < 0.7: b = 'redstone_block'
                elif r < 0.75: b = 'slime'
                elif r < 0.8: b = 'wooden_slab half=' + rng.choice(['top', 'bottom'])
                else: continue
            start.append('%d %d %d %s' % (x, y0 + 1, z, b))
            if rng.random() < 0.15: start.append('%d %d %d %s' % (x, y0 + 2, z, rng.choice(['cobblestone_wall', 'sandstone', 'rail', 'golden_rail shape=east_west', 'redstone_block'])))
    trig = []
    for _ in range(rng.randint(1, 4)):
        x, z = rng.randrange(-1, W + 1), rng.randrange(-1, W + 1); y = y0 + rng.choice([1, 1, 2, 0])
        k = rng.random()
        if k < 0.35: trig.append('poke %d %d %d redstone_block' % (x, y, z))
        elif k < 0.55: trig.append('poke %d %d %d air' % (x, y, z))
        elif k < 0.7: trig.append('pulse %d %d %d' % (x, y, z))
        elif k < 0.8: trig.append('poke %d %d %d %s shape=%s' % (x, y, z, rng.choice(['rail', 'golden_rail', 'detector_rail']), rng.choice(RS10[:2])))
        else: trig.append('update %d %d %d' % (x, y, z))
    return start, trig


ITEMS = ['stone', 'dirt', 'cobblestone', 'redstone', 'iron_ingot', 'ender_pearl', 'snowball', 'egg', 'bucket', 'diamond_sword', 'iron_shovel', 'saddle']


def ent_scenario(rng):
    """floor with rails, pistons (slime fronts), detector rails, walls / slabs as obstacles, and entities: minecarts of all types
    (inventories, fuel / push), falling sand / anvils, primed TNT; triggers power pistons and TNT."""
    st, tr = floor_scenario(rng)
    W = max(int(l.split()[0]) for l in st if l.split()[1] == str(YOFF)) + 1
    y0 = YOFF
    occ = set((int(l.split()[0]), int(l.split()[1]), int(l.split()[2])) for l in st)
    for _ in range(rng.randint(1, 6)):
        x, z = rng.randrange(W) + rng.random(), rng.randrange(W) + rng.random()
        k = rng.random(); v = lambda a: '%.3f' % rng.uniform(-a, a)
        if k < 0.45:
            t = rng.choice(['minecart', 'chest_minecart', 'hopper_minecart', 'furnace_minecart'])
            extra = ' yaw=%d' % rng.choice([0, 90, 180, -90, 45])
            if t == 'furnace_minecart': extra += ' fuel=%d pushx=%s pushz=%s' % (rng.choice([0, 40, 200]), v(1), v(1))
            if t in ('chest_minecart', 'hopper_minecart'):
                n = 27 if t == 'chest_minecart' else 5
                sl = [('%s*%d' % (it, rng.randint(1, {'diamond_sword': 1, 'iron_shovel': 1, 'saddle': 1}.get(it, 16)))) if rng.random() < 0.3 else '' for it in [rng.choice(ITEMS) for _ in range(n)]]
                extra += ' slots=' + ','.join(sl)
            if t == 'hopper_minecart' and rng.random() < 0.3: extra += ' enabled=0'
            tr.append('# entity') ; st.append('entity %s %.4f %.4f %.4f %s 0 %s%s' % (t, int(x) + 0.5, y0 + 1 + rng.choice([0.0625, 0.0, 0.5, 1.2]), int(z) + 0.5 if rng.random() < 0.6 else z, v(0.5), v(0.5), extra))
        elif k < 0.7:
            st.append('entity falling_block %.4f %.4f %.4f %s %s %s block=%s' % (x, y0 + rng.uniform(1.5, 4), z, v(0.2), v(0.3), v(0.2), rng.choice(['sand', 'sand', 'anvil'])))
        else:
            st.append('entity tnt %.4f %.4f %.4f %s %s %s fuse=%d' % (x, y0 + rng.uniform(1, 3), z, v(0.3), v(0.3), v(0.3), rng.randint(20, 80)))
    for _ in range(rng.randint(0, 3)):
        x, z = rng.randrange(W), rng.randrange(W)
        b = rng.choice(['sand', 'tnt', 'slime', 'sticky_piston facing=up', 'piston facing=' + rng.choice(FACES)])
        if (x, y0 + 3, z) not in occ: st.append('%d %d %d %s' % (x, y0 + 3, z, b))
    tr = [l for l in tr if not l.startswith('#')]
    return st, tr


ORACLE_ONLY = os.environ.get('ORACLE_ONLY', '0') == '1'


def oracle_report(scen):
    """oracle alone: JAVA-ERROR traces and sanity counters (no C comparison)."""
    err = 0; ext = moving = moved = landed = ents = 0
    for i in range(len(scen)):
        j = open(os.path.join(OUT, 's%05d.java' % i)).read()
        if j.startswith('JAVA-ERROR'):
            err += 1
            if err <= 5: print('JAVA-ERROR in s%05d (%s): %s' % (i, scen[i][2], j.strip()[:200]))
            continue
        ext += ('extended=true' in j); moving += ('piston_extension' in j)
        # entity motion: compare the entity lines of tick 0 and the last tick
        blocks = j.split('\nT ')
        e0 = [l.split('|')[0] for l in blocks[0].splitlines() if l.startswith('E ')]
        e1 = [l.split('|')[0] for l in blocks[-1].splitlines() if l.startswith('E ')]
        if e0: ents += 1
        if e0 and e0 != e1: moved += 1
        landed += (any('EntityFallingBlock' in l for l in e0) and not any('EntityFallingBlock' in l for l in e1))
    print('oracle only: %d scenarios, %d JAVA-ERROR; with extended pistons: %d, with piston_extension TEs: %d; with entities: %d (entity state changed: %d, '
          'falling block gone = landed: %d)' % (len(scen), err, ext, moving, ents, moved, landed))
    return err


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
    if ORACLE_ONLY: return oracle_report(scen)
    bad = 0; aborted = 0
    for i, (st, tr, lab) in enumerate(scen):
        base = os.path.join(OUT, 's%05d' % i)
        c = subprocess.run([UMC, base + '.start', base + '.trig', str(ticks)], capture_output=True, text=True).stdout
        j = open(base + '.java').read()
        if c.startswith('UNSUPPORTED') or 'UNSUPPORTED' in c: continue
        cl = c.splitlines(); jl = j.splitlines()
        if cl and cl[-1].startswith('ABORT'):
            aborted += 1
            last = cl[-1]; cl = cl[:-1]
            jl = jl[:len(cl)]
            # drop the possibly partial last tick block of the java side beyond C's last complete tick
            if cl:
                lastT = max(k for k, l in enumerate(cl) if l.startswith('T '))
                cl = cl[:lastT]; jl = jl[:lastT]
        if cl != jl:
            bad += 1
            if bad <= 5:
                k = next((k for k in range(min(len(cl), len(jl))) if cl[k] != jl[k]), min(len(cl), len(jl)))
                t = max([l for l in cl[:k + 1] if l.startswith('T ')] or ['T ?'])
                print('MISMATCH %s (%s) at line %d (%s):\n  C:    %s\n  JAVA: %s' % (base, lab, k, t, cl[k] if k < len(cl) else '<end>', jl[k] if k < len(jl) else '<end>'))
    print('%d scenarios, %d mismatches, %d C aborts (compared up to the abort)' % (len(scen), bad, aborted))
    return bad


def main():
    global M2, ENT, HEAVY
    flags = {x for x in sys.argv[1:] if x.startswith('--')}
    a = [x for x in sys.argv[1:] if not x.startswith('--')]
    if '--m1' in flags: M2 = False
    if '--ent' in flags: ENT = True
    if '--heavy' in flags: HEAVY = True
    if not a: sys.exit(__doc__)
    if a[0] == 'cases':
        ticks = int(a[1]) if len(a) > 1 else 60
        scen, skipped = [], []
        cd = os.path.join(ROOT, 'ai', 'testing', 'cases')
        for c in sorted(os.listdir(cd)):
            if not os.path.exists(os.path.join(cd, c, 'start.txt')): continue
            runs = convert_case(os.path.join(cd, c))
            if not runs: skipped.append(c); continue
            for st, tr, lab in runs: scen.append((st, tr, c + ' / ' + lab))
        print('cases: %d runs, skipped (observer / glazed terracotta / honey / coral / entity / fire trigger): %s' % (len(scen), ', '.join(skipped)))
        sys.exit(1 if run_all(scen, ticks) else 0)
    if a[0] == 'random':
        n, seed = int(a[1]), int(a[2]); ticks = int(a[3]) if len(a) > 3 else 30
        rng = random.Random(seed)
        ents = os.environ.get('ENTS') == '1' or '--ents' in flags
        floor = os.environ.get('FLOOR') == '1' or '--floor' in flags
        gen = ent_scenario if ents else floor_scenario if floor else random_scenario
        scen = [gen(rng) + ('random %d' % i,) for i in range(n)]
        sys.exit(1 if run_all(scen, ticks) else 0)
    sys.exit(__doc__)


if __name__ == '__main__':
    main()
