"""watcher.py: automatic trigger search for a machine schematic (no GUI).
search(world) runs short Lean simulations (one umtest process per candidate trigger, in parallel, total wall budget) and ranks them:
periodic (shortest non-zero period first, then flying machine, faster = better) > things move (more block writes) > only state toggles > nothing.
Candidates: (a) every observer fires, (b) no observers: every piston/sticky piston gets a neighbour update, (c) nothing moved yet:
every redstone block is removed (poke air). Triggers are tuples (kind, x, y, z), kind fire|update|air|redstone_block."""
import os, sys, json, time, tempfile, subprocess
from concurrent.futures import ThreadPoolExecutor, wait
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'tools'))
import decode, litematic, speed, run_case

DEFAULT_DIR = '/home/dryhb/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/instances/26.3/minecraft/schematics'
DEFAULT_RE = r'.*s\.litematic$'
SEARCH_TICKS, LONG_TICKS, BUDGET = 20, 100, 1.0

_built = []
def build_once():
    """lake build umtest once per process (as run_case.build); skipped when the binary exists."""
    if not _built and not os.path.exists(run_case.BIN): run_case.build()
    _built.append(1)

def read_world(path):
    """-> {(x,y,z): (name, props)} absolute coordinates as stored in the file (air skipped)."""
    return {(x, y, z): (n, p) for x, y, z, n, p in litematic.read(path)}

def lines(world): return '\n'.join(decode.line(*p, *w) for p, w in sorted(world.items())) + '\n'

def candidates(world, stage):
    """stage 'a' observers (fire), 'b' pistons (update), 'c' redstone blocks (remove)."""
    kind, names = {'a': ('fire', ('observer',)), 'b': ('update', ('piston', 'sticky_piston')), 'c': ('air', ('redstone_block',))}[stage]
    return [(kind, *p) for p, (n, _) in sorted(world.items()) if n in names]

def trig_line(t): return decode.parse_trigger([t[1], t[2], t[3], t[0]])
def trig_label(t): return '%s %d %d %d' % t

def period(N, minc=2):
    """like speed.period but allows p up to n//2: from `start` on tick k+p == tick k translated by one constant d, >= minc periods of evidence."""
    sub = lambda a, b: tuple(x - y for x, y in zip(a, b)); n = len(N)
    for p in range(1, n // minc + 1):
        k = n - 1 - p; d = None
        while k >= 0 and N[k + p][1] == N[k][1] and (d is None or sub(N[k + p][0], N[k][0]) == d):
            d = sub(N[k + p][0], N[k][0]); k -= 1
        st = k + 1
        if d is not None and n - 1 - st >= minc * p: return p, st, d
    return None

def metrics(tr):
    """trace dict -> {flying, bps, period, disp, moved, changes, last_change}.
    changes = block writes ('w' log entries, ticks >= 1); moved = some write changes the block type (not only a state like powered);
    last_change = last tick with a write."""
    ch = 0; moved = False; last = 0
    for f in tr['ticks'][1:]:
        for e in f.get('log', ()):
            if e[0] == 'w':
                ch += 1; last = f['t']
                if e[4].partition('[')[0] != e[5].partition('[')[0]: moved = True
    m = dict(periodic=False, flying=False, bps=0.0, period=None, disp=None, moved=moved, changes=ch, last_change=last)
    r = period([speed.norm(f['blocks']) for f in tr['ticks']])
    if r and (any(r[2]) or r[0] > 1):   # period 1 without displacement = the state just settled
        m.update(periodic=True, period=r[0], disp=r[2])
        if any(r[2]): m.update(flying=True, bps=20 * sum(map(abs, r[2])) / r[0])
    return m

def rank(m): return (m['periodic'], -(m['period'] or 0), m['flying'], m['bps'], m['moved'], m['changes'])   # periodic first, shortest period first

def simulate(start_txt, trig, ticks, d, name, timeout=60, procs=None):
    """one umtest run in dir d with trigger list `trig` (tuples, or none = world as is). -> (metrics, trace path). Raises on failure."""
    tf, tj = os.path.join(d, name + '.trig'), os.path.join(d, name + '.json')
    open(tf, 'w').write('\n'.join([trig_line(t) for t in trig] + ['noauto']) + '\n')
    p = subprocess.Popen([run_case.BIN, start_txt, tf, start_txt, str(ticks), tj], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if procs is not None: procs.append(p)
    try: out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired: p.kill(); p.communicate(); raise
    if p.returncode or not os.path.exists(tj): raise RuntimeError((out + err).strip()[-500:] or 'umtest failed')
    return json.load(open(tj)), tj

def search(world, budget=BUDGET, ticks=SEARCH_TICKS, workers=None, workdir=None):
    """-> dict(cands=[(trigger, metrics)] best first, best=(trigger, metrics) or None, trace=path of best's trace (in workdir), workdir,
    elapsed, timed_out, n). The budget covers the whole search (process starts included); unstarted candidates are dropped when over it."""
    t0 = time.time(); dl = t0 + budget; d = workdir or tempfile.mkdtemp(prefix='um_watch_')
    st = os.path.join(d, 'start.txt'); open(st, 'w').write(lines(world)); res = []; to = False; cnt = [0]; procs = []
    def job(t):
        left = dl - time.time()
        if left <= 0: return None
        cnt[0] += 1; i = cnt[0]
        try: tr, tj = simulate(st, [t], ticks, d, 'c%d' % i, timeout=left + 0.2, procs=procs)
        except Exception: return None
        return t, metrics(tr), tj
    ex = ThreadPoolExecutor(workers or os.cpu_count() or 4)
    try:
        for stage in 'abc':
            if stage == 'b' and res_has_observers(world): continue
            if stage == 'c' and any(m['moved'] for _, m, _ in res): continue
            cs = candidates(world, stage)
            if not cs: continue
            futs = [ex.submit(job, t) for t in cs]; wait(futs, timeout=max(0, dl - time.time()))
            for f in futs:
                if f.done() and f.result(): res.append(f.result())
                else: f.cancel(); to = True
            if time.time() >= dl: to = True; break
    finally:
        for p in procs:
            if p.poll() is None: p.kill()   # over budget: stop running candidates
        ex.shutdown(wait=False, cancel_futures=True)
    res.sort(key=lambda r: rank(r[1]), reverse=True)
    best = res[0] if res else None
    out = dict(cands=[(t, m) for t, m, _ in res], best=(best[0], best[1]) if best else None, trace=best[2] if best else None,
               workdir=d, elapsed=time.time() - t0, timed_out=to, n=len(res))
    return out

def res_has_observers(world): return any(n == 'observer' for n, _ in world.values())

def run_final(world, trig, d):
    """chosen trigger -> (trace path, metrics, ticks). If blocks still change in the last 2 ticks of the 20 ticks, rerun with 100 ticks."""
    st = os.path.join(d, 'start.txt')
    if not os.path.exists(st): open(st, 'w').write(lines(world))
    tr, tj = simulate(st, [trig], SEARCH_TICKS, d, 'final20'); m = metrics(tr)
    if m['last_change'] >= SEARCH_TICKS - 1:
        tr, tj = simulate(st, [trig], LONG_TICKS, d, 'final100'); m = metrics(tr); return tj, m, LONG_TICKS
    return tj, m, SEARCH_TICKS

def describe(m):
    if m['flying']: return 'flying machine %.2f b/s (period %d, disp %s)' % (m['bps'], m['period'], m['disp'])
    if m['periodic']: return 'oscillates in place (period %d)' % m['period']
    if m['moved']: return 'moves (%d writes)' % m['changes']
    return 'state toggles only (%d writes)' % m['changes'] if m['changes'] else 'nothing moves'

class Tracker:
    """polling file detector: poll(files) with files = {path: (mtime, size)} -> paths that are new/modified and stable
    (same mtime and size at two consecutive polls)."""
    def __init__(s): s.seen = {}; s.done = {}
    def poll(s, files):
        ready = []
        for p, k in files.items():
            if s.seen.get(p) == k and s.done.get(p) != k: s.done[p] = k; ready.append(p)
            s.seen[p] = k
        for p in list(s.seen):
            if p not in files: s.seen.pop(p); s.done.pop(p, None)
        return ready

def scan(folder, rx):
    """read-only listing {path: (mtime_ns, size)} of files whose name matches rx."""
    out = {}
    try:
        for e in os.scandir(folder):
            if e.is_file() and rx.match(e.name):
                st = e.stat(); out[e.path] = (st.st_mtime_ns, st.st_size)
    except OSError: pass
    return out
