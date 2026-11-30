#!/usr/bin/env python3
"""run_case.py <name>: decode litematics, run the umtest binary (call build() first) (auto observer-fire runs + manual pokes), write result.json, trace.json."""
import sys, os, json, re, subprocess, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'tools'))
import decode, litematic, speed

LEAN = os.path.join(HERE, '..', 'lean')
BIN = os.path.join(LEAN, '.lake', 'build', 'bin', 'umtest')

def build():
    """`lake build umtest` once; run() then calls the binary directly (safe to run many cases in parallel)."""
    p = subprocess.run(['lake', 'build', 'umtest'], cwd=LEAN, capture_output=True, text=True)
    if p.returncode: raise RuntimeError('lake build failed:\n' + (p.stdout + p.stderr)[-2000:])

def shift(sc, sb):
    """Lean coords = start-schematic coords + shift; optional scenario "origin": [x,y,z] = world coords of start's min corner
    (hash order depends on them)."""
    if sc.get('origin') and sb: return tuple(sc['origin'][i] - min(b[i] for b in sb) for i in range(3))
    return (0, 0, 0)

def find_trigger(d, sc, sb):
    """no end schematic and no trigger: the watcher's search picks the trigger giving the shortest non-zero period and stores it in scenario.json."""
    import watcher
    r = watcher.search({(b[0], b[1], b[2]): (b[3], b[4]) for b in sb}, budget=15)
    if not r['best']: return sc
    k, x, y, z = r['best'][0]; sc = dict(sc, triggers=[{'x': x, 'y': y, 'z': z, 'kind': k} if k in ('fire', 'update') else {'x': x, 'y': y, 'z': z, 'block': k}], auto_observers=False)
    json.dump(sc, open(os.path.join(d, 'scenario.json'), 'w'), indent=1); return sc

def period_verdict(d, res):
    """no end.litematic: the verdict is the period finder's. valid = a machine repeats (period > 1 or displaced) from some tick on; else the closest repeats."""
    tr = json.load(open(os.path.join(d, 'trace.json'))); sp = res['_sp'] = speed.speed(tr); res['trigger'] = tr.get('run'); res['match_ticks'] = []
    if 'period' in sp and (any(sp['pdisp']) or sp['period'] > 1):
        res.update(verdict='valid', message='period %d ticks from tick %d, displacement %s per period (%.3f b/s), %.1f cycles seen' % (sp['period'], sp['start'], sp['pdisp'], sp['pbps'], sp['cycles']))
    elif 'period' in sp: res.update(verdict='nomatch', message='settles: the world stops changing from tick %d (no period)' % sp['start'])
    else: res.update(verdict='nomatch', message='no exact period within %d ticks. Closest repeats (period, displacement, differing blocks): %s' % (len(tr['ticks']) - 1, speed.near_periods(tr)))

def run(name):
    d = os.path.join(HERE, 'cases', name); w = lambda f, s: open(os.path.join(d, f), 'w').write(s)
    try: os.remove(os.path.join(d, 'trace.json'))
    except OSError: pass
    t0 = time.time(); res = {'verdict': 'error', 'match_ticks': [], 'message': ''}; sc = {}
    try:
        sc = json.load(open(os.path.join(d, 'scenario.json')))
        sb = litematic.read(os.path.join(d, 'start.litematic')); has_end = os.path.exists(os.path.join(d, 'end.litematic'))   # no end: period finder
        eb = litematic.read(os.path.join(d, 'end.litematic')) if has_end else sb
        if not has_end and not sc.get('triggers'): sc = find_trigger(d, sc, sb)
        sh = shift(sc, sb)
        mv = lambda bl: [(b[0] + sh[0], b[1] + sh[1], b[2] + sh[2]) + tuple(b[3:]) for b in bl]
        w('start.txt', '\n'.join(decode.line(*b) for b in mv(sb)) + '\n')
        w('end.txt', '\n'.join(decode.line(*b) for b in mv(eb)) + '\n')
        def trg(t):
            x, y, z, b = (t['x'], t['y'], t['z'], t.get('kind') or t['block']) if isinstance(t, dict) else t
            return decode.parse_trigger([x + sh[0], y + sh[1], z + sh[2], b])
        tl = [trg(t) for t in sc.get('triggers', [])]
        w('trigger.txt', '\n'.join(tl + ([] if sc.get('auto_observers', True) else ['noauto'])) + '\n')
        p = subprocess.run([BIN] + [os.path.join(d, f) for f in ('start.txt', 'trigger.txt', 'end.txt')]
                           + [str(sc.get('max_ticks', 20)), os.path.join(d, 'trace.json')], cwd=LEAN, capture_output=True, text=True, timeout=1800)
        w('trace.txt', p.stdout + (p.stderr if p.returncode else ''))
        runs = [json.loads(l[4:]) for l in p.stdout.splitlines() if l.startswith('RUN ')]
        res['runs'] = runs; good = [r for r in runs if r['match_ticks']]
        for r in runs:   # name the manual run after its trigger lines
            if r['label'] == 'manual' and tl: r['label'] = 'manual: ' + '; '.join(tl)
        res['trigger'] = good[0]['label'] if good else None
        m = re.search(r'^RESULT match_ticks=\[(.*?)\]', p.stdout, re.M)
        if m:
            res.update(verdict='valid', match_ticks=good[0]['match_ticks'] if good else [])
        elif 'RESULT nomatch' in p.stdout:
            res.update(verdict='nomatch', message=p.stdout.split('RESULT nomatch', 1)[1].strip()[:2000])
        else:
            res['message'] = (p.stderr or p.stdout).strip()[-1000:]
        if not has_end and os.path.exists(os.path.join(d, 'trace.json')): period_verdict(d, res); res['trigger'] = next((r['label'] for r in runs if r['label'].split(':')[0] == res['trigger']), res['trigger'])
        m = re.search(r'^SIMTIME (\d+) us', p.stdout, re.M)
        if m: res['sim'] = int(m[1]) / 1e6
    except decode.Unsupported as e: res['message'] = str(e); w('trace.txt', 'ERROR ' + str(e) + '\n')
    except Exception as e: res['message'] = '%s: %s' % (type(e).__name__, e)
    res['wall'] = round(time.time() - t0, 3); res['timestamp'] = time.strftime('%Y-%m-%d %H:%M:%S')
    json.dump({k: v for k, v in res.items() if k != '_sp'}, open(os.path.join(d, 'result.json'), 'w'), indent=1)
    json.dump(stats(d, res, sc), open(os.path.join(d, 'stats.json'), 'w'), indent=1)
    return res

def stats(d, res, sc):
    """stats.json (trusted statistics source, read by the GUI Statistics tab and CSV export)."""
    runs = len(res.get('runs', [])); mt = sc.get('max_ticks', 20); tk = mt * runs; w, sm = res.get('wall'), res.get('sim')
    o = dict(case=os.path.basename(d), verdict=res['verdict'], timestamp=res['timestamp'], trigger=res.get('trigger'), runs=runs, max_ticks=mt,
             sim_ticks=tk, wall_s=w, sim_s=sm, wall_tps=round(tk / w, 1) if w and tk else None, sim_tps=round(tk / sm) if sm and tk else None,
             first_match=(res.get('match_ticks') or [None])[0], n_matches=len(res.get('match_ticks') or []))
    sp = res.pop('_sp', None)   # already computed by period_verdict (no end schematic)
    if sp is None:
        try: sp = speed.speed(json.load(open(os.path.join(d, 'trace.json'))))
        except Exception: sp = {}
    o['match_period'] = sp.get('match_period'); o['match_disp'] = sp.get('disp')
    if 'period' in sp:
        moving = any(sp['pdisp'])
        o.update(motion='periodic' if moving else ('settles' if sp['period'] == 1 else 'oscillates'), period=sp['period'], start=sp['start'],
                 disp=sp['pdisp'], bpt=sp['pbpt'], bps=sp['pbps'], cycles=sp['cycles'], ratio=sp['ratio'])
    else: o['motion'] = 'none'
    return o

if __name__ == '__main__':
    build(); r = run(sys.argv[1]); print(r['verdict'], r['match_ticks'], r['message'][:300])
