"""Dynamic oracle: run a configuration through the real Lean engine (umtest binary, lean/UM/TestMain.lean)
and return per-tick worlds + ghost-log events.  Also block <-> text (de)serialisation shared with xcheck.py.

    tr = run(world, triggers=[('poke',(0,0,0),RS)], ticks=8)
    tr[3].world      # dict pos->block after tick 3 (tick 0 = right after the triggers, before any tick)
    tr[3].events     # [('e', pos, type, b0, b1, accepted)] block events queued/seen this tick (also 'w' writes, 's' ticks)
    tr.n_extended(3) # extended piston bases after tick 3
Triggers: ('poke', pos, block) | ('fire', pos) [observer fires: 2-tick schedule] | ('update', pos) [neighbour update].
umtest runs the engine under the OOS model assumptions (tr[t].oos is a string if a run left the model's scope).
All runs go through systemd-run with a memory cap; `run_many` runs configs in parallel threads."""
import json, os, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
from model import *

LEAN = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean'))
UMTEST = os.path.join(LEAN, '.lake', 'build', 'bin', 'umtest')
CAP = ['systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=8G', '-p', 'MemorySwapMax=0', 'timeout', '600']


# ---- block <-> text ---------------------------------------------------------------------------------
def _b(x): return '1' if x else '0'


def to_line(p, b):
    """`x y z name k=v ...` (TestMain / decode.py input syntax)."""
    k = b[0]
    if k == 'air': s = 'air'
    elif k == 'sandstone': s = 'sandstone'
    elif k == 'glass': s = 'glass'
    elif k == 'redstone': s = 'redstone_block'
    elif k == 'slime': s = 'slime_block'
    elif k == 'honey': s = 'honey_block'
    elif k == 'terracotta': s = f'cyan_glazed_terracotta facing={b[1]}'
    elif k == 'observer': s = f'observer facing={b[1]} powered={_b(b[2])}'
    elif k == 'note': s = f'note_block instrument={b[1]} note={b[2]} powered={_b(b[3])}'
    elif k == 'lamp': s = f'redstone_lamp lit={_b(b[1])}'
    elif k == 'piston': s = f'piston sticky={_b(b[1])} facing={b[2]} extended={_b(b[3])}'
    elif k == 'head': s = f'piston_head sticky={_b(b[1])} facing={b[2]} short={_b(b[3])}'
    else: raise ValueError(b)
    return '%d %d %d %s' % (p[0], p[1], p[2], s)


def parse_state(s):
    """Minecraft state string as printed by umtest's trace, e.g. 'sticky_piston[extended=true,facing=east]'."""
    name, _, rest = s.partition('[')
    kv = dict(a.split('=') for a in rest.rstrip(']').split(',')) if rest else {}
    t = lambda k: kv[k] == 'true'
    if name == 'air': return AIR
    if name in ('sandstone', 'glass', 'slime_block', 'honey_block', 'redstone_block'):
        return {'slime_block': SLIME, 'honey_block': HONEY, 'redstone_block': RS, 'sandstone': SAND, 'glass': GLASS}[name]
    if name == 'cyan_glazed_terracotta': return Terracotta(kv['facing'])
    if name == 'observer': return Obs(kv['facing'], t('powered'))
    if name == 'note_block': return Note(kv['instrument'], int(kv['note']), t('powered'))
    if name == 'redstone_lamp': return Lamp(t('lit'))
    if name in ('piston', 'sticky_piston'): return Piston(kv['facing'], name == 'sticky_piston', t('extended'))
    if name == 'piston_head': return Head(kv['facing'], kv['type'] == 'sticky', t('short'))
    if name == 'moving_piston': return ('moving', kv['type'] == 'sticky', kv['facing'])
    raise ValueError(s)


# ---- traces ---------------------------------------------------------------------------------------------
class Tick:
    def __init__(self, d):
        self.t, self.oos = d['t'], d['oos']
        self.world = {(x, y, z): parse_state(s) for x, y, z, s in d['blocks']}
        self.log = [self._norm(e) for e in d['log']]
        self.events = [e for e in self.log if e[0] in ('e', 'w', 's')]
        # normalised ghost-log entries: ('e', pos, type, b0, b1, accepted) block event,
        # ('w', pos, old, new, site) cell write, ('s', pos, type, trigger, prio, accepted) scheduled tick,
        # ('phase', name), ('be', ...) moving-block entity

    @staticmethod
    def _norm(e):
        k = e[0]
        if k in ('e', 's'): return (k, tuple(e[1:4])) + tuple(e[4:])
        if k == 'w': return (k, tuple(e[1:4]), parse_state(e[4]), parse_state(e[5]), e[6])
        return tuple(e)

    def count(self, pred): return sum(1 for b in self.world.values() if pred(b))
    def n_extended(self): return self.count(lambda b: b[0] == 'piston' and b[3])
    def block_events(self): return [e for e in self.log if e[0] == 'e' and e[-1]]
    def writes(self): return [e for e in self.log if e[0] == 'w']


class Trace(list):
    """list of Tick (index = tick number, 0 = after triggers)."""
    @property
    def oos(self): return next((t.oos for t in self if t.oos), None)
    def n_extended(self, t=None):
        return self[t].n_extended() if t is not None else [x.n_extended() for x in self]
    def max_extended(self): return max(self.n_extended())


def run(world, triggers=(), ticks=8):
    """Run one configuration; returns Trace.  world: dict pos->block (air omitted)."""
    with tempfile.TemporaryDirectory() as d:
        P = lambda n: os.path.join(d, n)
        with open(P('start.txt'), 'w') as f:
            for p, b in world.items():
                if not is_air(b): f.write(to_line(p, b) + '\n')
        with open(P('trig.txt'), 'w') as f:
            f.write('noauto\n')
            for tg in triggers:
                if tg[0] == 'poke': f.write('poke ' + to_line(tg[1], tg[2]) + '\n')
                else: f.write('%s %d %d %d\n' % ((tg[0],) + tuple(tg[1])))
        open(P('end.txt'), 'w').close()
        r = subprocess.run(CAP + [UMTEST, P('start.txt'), P('trig.txt'), P('end.txt'), str(ticks), P('trace.json')],
                           capture_output=True, text=True)
        if not os.path.exists(P('trace.json')):
            raise RuntimeError('umtest failed: ' + r.stdout[-500:] + r.stderr[-500:])
        with open(P('trace.json')) as f: j = json.load(f)
    return Trace(Tick(t) for t in j['ticks'])


def run_many(jobs, workers=8):
    """jobs: list of (world, triggers, ticks); parallel."""
    with ThreadPoolExecutor(workers) as ex:
        return list(ex.map(lambda j: run(*j), jobs))
