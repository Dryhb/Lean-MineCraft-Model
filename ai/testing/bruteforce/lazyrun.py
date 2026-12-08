#!/usr/bin/env python3
"""lazyrun.py: runner for the trace-guided (lazy) cubic_force search (umcube_lazy, mode Y).

  python3 lazyrun.py N [--workers 12] [--budget 1000000] [--thr 249] [--out DIR] [--check]

The lazy search enumerates the labelled placements by running the engine on a PARTIAL state: the first read of an
undecided cell decides it (air or one of the K block codes), backtracking is re-execution with the decision trail as a
prefix.  Everything it prints is exact (same prunes as the index search, evaluated early); see ai/flat/README.md.

Scheduling: a task is "piston code t + prefix of branching decisions".  A worker that used `budget` engine runs stops and
hands the unexplored rest of its tree back as new tasks (work splitting), so every core stays busy.  Speeds are reported
per CPU-second (resource usage of the worker processes), NOT per wall-second, and the average core utilisation is printed.

Results (in DIR, default ./lazy_N<N>): states.txt (one line per state with outcome >= thr: cells codes t outcome gt),
stats.json (runs, full states, states passing the prunes, outcome histogram, wall, CPU, utilisation).
"""
import signal, argparse, collections, json, os, resource, sqlite3, subprocess, sys, threading, time, tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cube

BIN = os.path.join(HERE, "..", "..", "flat", "c", "umcube_lazy")
TOML = os.path.join(HERE, "problem", "cubic_force", "problem.toml")
EXPECT = {(5, False): 1.04e7, (6, False): 2.09e9, (5, True): 3.71e7, (6, True): 9.46e9}   # engine runs: measured (update roots N=5, 6; fire roots N=5, east-west mirror only); N=6 fire: measured 9.46e9 (run 7, 2026-12-08: 9.29e9 at the last checkpoint + 1.71e8 for the 361 unfinished tasks, counted exactly); the first estimate was 7.5e9


def table(n):
    t = tomllib.load(open(TOML, "rb")); d = t["defaults"]
    return cube.Table({"geometry": {"size": 4, "count": n}, "world": d["world"], "alphabet": d["alphabet"], "blocks": t["alphabets"]["K"]})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int, nargs="?", default=0, help="N (CLI mode); GUI mode (--db) takes it from the run")
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--budget", type=int, default=1_000_000, help="engine runs per task before it splits itself")
    ap.add_argument("--thr", type=int, default=249, help="record states with outcome >= thr (250 = flying)")
    ap.add_argument("--out", default=None)
    ap.add_argument("--fire", action="store_true", help="roots are observers that FIRE (umtest `fire`), no redstone block needed; default roots are pistons that get one block update")
    ap.add_argument("--binary", default=BIN)
    ap.add_argument("--db", help="GUI mode (BF manage launcher): results db; the run's N and root kind come from --problem; flying machines are stored in the db at the end (a stopped search stores nothing)")
    ap.add_argument("--problem", default=os.path.join(HERE, "problem", "cubic_force_lazy", "problem.toml"))
    ap.add_argument("--start-run", type=int, default=0, help="GUI mode: the run of --problem to compute (its geometry.count = N, trigger kind fire = observer roots)")
    ap.add_argument("--status", action="store_true", help="GUI mode: print the runs stored in --db and exit")
    ap.add_argument("--fresh", action="store_true", help="ignore a checkpoint in the out dir and start from scratch (default: resume)")
    ap.add_argument("--time-limit", type=float, default=0, help="stop taking new tasks after this many seconds (throughput samples only; the result is then partial)")
    ap.add_argument("--expect-runs", type=float, default=0, help="expected total engine runs (probe estimate), only for the progress / ETA display")
    ap.add_argument("--max-tasks", type=int, default=0, help="stop after this many tasks (timing samples only; the result is then partial)")
    a = ap.parse_args(); prob = None
    if a.db:
        import problems
        prob = problems.load(a.problem)
        if a.status:
            if os.path.exists(a.db):
                con = sqlite3.connect(f"file:{a.db}?mode=ro", uri=True)
                for r, sim, wall, nf in con.execute("SELECT runs.run, sim, wall, (SELECT COUNT(*) FROM special WHERE special.run=runs.run AND code=250) FROM runs ORDER BY run"): print(f"run {r}: {sim:,} states pass the prunes, {nf} flying machines, wall {wall:.0f} s")
            else: print("no database yet")
            return
        if a.start_run not in prob.runs: sys.exit(f"run {a.start_run} is not in {a.problem}")
        rc = prob.runs[a.start_run]; a.n = int(rc["geometry"]["count"]); a.fire = rc.get("trigger", {}).get("kind") == "fire"
        if not a.expect_runs: a.expect_runs = EXPECT.get((a.n, a.fire), 0)
        print(f"run {a.start_run}: N={a.n}, roots = {'observers that FIRE (no redstone block needed)' if a.fire else 'pistons that get one block update'}, {a.workers} workers", flush=True)
    N = a.n; out = a.out or os.path.join(HERE, f"lazy_N{N}"); os.makedirs(out, exist_ok=True)
    tab = table(N)
    cmd = [a.binary, tab.spec(), "400", "-8", "56", "-8", "16", "16", "16", "4", str(N), "Y", "0"]

    cv = threading.Condition(); queue = collections.deque(); busy = [0]; done_tasks = [0]; stop = [False]
    tot = collections.Counter(); hist = collections.Counter(); fl = []; nrec = [0]   # fl = the FLYING (250) state lines only; nrec = number of recorded states (33M+ at N=6 fire: never keep or scan them in Python, that starved the workers of the GIL)
    inflight = set(); resumed = [False]; wall0 = 0.0
    ck = os.path.join(out, "checkpoint.json"); sp = os.path.join(out, "states.txt"); bst = os.stat(a.binary); bkey = [bst.st_size, int(bst.st_mtime)]
    if os.path.exists(ck) and not a.fresh and os.path.exists(sp):   # RESUME: the unfinished tasks (queue + the ones that were running) and the totals of the finished ones
        c = json.load(open(ck))
        if c["key"] == [N, a.fire, a.thr, bkey]:
            with open(sp, "r+") as f: f.truncate(c["states_bytes"])   # states of tasks that finished after the checkpoint are found again when those tasks are redone
            with open(sp) as f:
                for l in f:
                    nrec[0] += 1
                    if l.split()[-2] == '250': fl.append(l)
            queue.extend((t_, tuple(p_)) for t_, p_ in c["pending"]); tot.update(c["tot"]); hist.update({int(k): v for k, v in c["hist"].items()})
            done_tasks[0] = c["done_tasks"]; wall0 = c["wall"]; resumed[0] = True
            print(f"RESUMING from {ck}: {tot['runs']:.4g} engine runs already done, {len(queue)} tasks left, {nrec[0]} states kept ({len(fl)} flying)", flush=True)
        else: print(f"checkpoint {ck} belongs to another configuration (N / roots / threshold / engine binary): ignored, starting from scratch", flush=True)
    sf = open(sp, "a" if resumed[0] else "w")   # recorded states are appended as they are found
    t0 = time.time() - wall0; r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    def checkpoint():   # consistent under the lock: totals / states file / tasks not finished (a running task is redone from its start)
        with cv:
            c = dict(key=[N, a.fire, a.thr, bkey], tot=dict(tot), hist={str(k): v for k, v in hist.items()}, done_tasks=done_tasks[0], wall=time.time() - t0,
                     states_bytes=sf.tell(), pending=[[t_, list(p_)] for t_, p_ in list(queue) + list(inflight)])
        json.dump(c, open(ck + ".tmp", "w")); os.replace(ck + ".tmp", ck)

    def worker():
        p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1, env=dict(os.environ, LZFIRE="1" if a.fire else "0"))
        np_ = int(p.stdout.readline().split()[1])
        with cv:
            if not queue and not busy[0] and not done_tasks[0] and not resumed[0]:
                for t in range(np_): queue.append((t, ()))
                cv.notify_all()
        while True:
            with cv:
                while not queue and busy[0] and not stop[0]: cv.wait()
                if stop[0] or (not queue and not busy[0]): cv.notify_all(); break
                if (a.max_tasks and done_tasks[0] + busy[0] >= a.max_tasks) or (a.time_limit and time.time() - t0 > a.time_limit): stop[0] = True; cv.notify_all(); break
                t, pre = queue.popleft(); busy[0] += 1; inflight.add((t, pre))
                bud = a.budget if len(queue) >= 3 * a.workers else max(20000, a.budget // 25)   # short queue (start, tail): split early so no core idles
            p.stdin.write(f"{t} {bud} {a.thr} {len(pre)} {' '.join(map(str, pre))}\n"); p.stdin.flush()
            kids = []; st = []; found = []
            while True:
                l = p.stdout.readline()
                if not l: raise RuntimeError("worker died")
                if l.startswith("STATS"): st = l.split(); break
                if l.startswith("K "): v = list(map(int, l.split()[1:])); kids.append((v[0], tuple(v[2:2 + v[1]])))
                elif l.strip(): found.append(l)
            with cv:
                for k, x in zip(("runs", "full", "pass", "dead", "cuts"), st[1:6]): tot[k] += int(x)
                for x in st[6:]: b, c = x.split(":"); hist[int(b)] += int(c)
                nrec[0] += len(found); fl.extend(l for l in found if l.split()[-2] == '250'); sf.writelines(found); sf.flush(); queue.extend(kids); inflight.discard((t, pre)); busy[0] -= 1; done_tasks[0] += 1; cv.notify_all()
        p.stdin.close(); p.wait()

    def snapshot():   # store the flying machines found so far as a PARTIAL run (done_raw = fraction of the expected engine runs)
        import lazyimport
        with cv: tt = dict(tot); hh = dict(hist); st = list(fl)
        stats = dict(runs=tt["runs"], **{"pass": tt["pass"]}, outcome_hist={str(k): v for k, v in sorted(hh.items())}, cpu_s=0.0, wall_s=time.time() - t0)
        return lazyimport.store(a.db, prob, a.start_run, st, stats, a.fire, partial=min(0.99, tt["runs"] / a.expect_runs) if a.expect_runs else 0.0)
    ths = [threading.Thread(target=worker) for _ in range(a.workers)]
    for th in ths: th.start()
    def cpustat():   # system-wide (busy, total) jiffies from /proc/stat
        v = list(map(int, open("/proc/stat").readline().split()[1:])); return v[0] + v[1] + v[2] + v[5] + v[6], sum(v[:8])
    intr = [False]; signal.signal(signal.SIGINT, lambda *_: intr.__setitem__(0, True))   # a flag, not an exception: Ctrl-C can arrive anywhere (progress line, db write, join) and must never abort a save
    last = 0; lastp = 0; lastsnap = time.time(); cs = cpustat(); cp0 = cs; samples = []
    while any(th.is_alive() for th in ths):
        time.sleep(1.0)
        if intr[0]:   # stop (GUI Ctrl-C, possibly sent twice): finish the running tasks, checkpoint, store what was found as a PARTIAL run
            with cv: stop[0] = True; cv.notify_all()
            for th in ths: th.join()
            checkpoint(); n = snapshot() if a.db else 0
            print(f"\nstopped: the search is INCOMPLETE ({nrec[0]} states recorded so far in {out}/states.txt)" + (f"; stored as a PARTIAL run in {a.db}: {n} flying machines found so far. Starting again RESUMES from the checkpoint (the db rows are replaced)." if a.db else ""), flush=True); sys.exit(130)
        if a.db and time.time() - lastsnap >= 60:   # every minute: checkpoint (resume point) + the flying machines found so far become visible in BF results (PARTIAL)
            lastsnap = time.time()
            try: checkpoint(); snapshot()
            except Exception as e: print(f"\n[snapshot failed: {e}]", flush=True)
        if a.db and time.time() - lastp >= 2:   # BF manage progress line (launcher regex, redrawn): bar, % of the expected engine runs, rate per wall / CPU second, ETA, flying so far
            lastp = time.time(); el = lastp - t0; rr = tot["runs"]; c3 = cpustat(); cores = (os.cpu_count() or 1) * (c3[0] - cp0[0]) / max(c3[1] - cp0[1], 1); cp0 = c3   # system-wide busy cores since the last line (child CPU times are only known at the end)
            f = min(0.99, rr / a.expect_runs) if a.expect_runs else 0.0; eta = (el * (1 / f - 1)) if f > 0.005 else 0; bar = "#" * int(30 * f) + "-" * (30 - int(30 * f))
            sys.stdout.write(f"\r    [{bar}] {100 * f:5.1f}%  {rr:.3g}/~{a.expect_runs:.3g} engine runs  {rr / max(el, 1e-9):.3g} runs/s  {cores:.1f} of {os.cpu_count()} threads busy  flying {len(fl)}  tasks {done_tasks[0]} (queued {len(queue)})  ETA {int(eta // 3600)}h{int(eta % 3600 // 60):02d}m   "); sys.stdout.flush()
        if time.time() - last >= 15:
            last = time.time(); c2 = cpustat(); pct = 100.0 * (c2[0] - cs[0]) / max(c2[1] - cs[1], 1); cs = c2; samples.append(pct)
            with cv:
                print(f"[{time.time() - t0:6.0f}s] system CPU {pct:4.0f}% busy, tasks done {done_tasks[0]}, queued {len(queue)}, busy workers {busy[0]}, runs {tot['runs']:.4g}, flying so far {len(fl)}" + (f", ~{100 * tot['runs'] / a.expect_runs:.0f}% of expected, ETA {(time.time() - t0) * (a.expect_runs / max(tot['runs'], 1) - 1):.0f}s" if a.expect_runs else ""), flush=True)
    for th in ths: th.join()
    wall = time.time() - t0; r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = r1.ru_utime + r1.ru_stime - r0.ru_utime - r0.ru_stime
    sf.close()
    if not (a.max_tasks or a.time_limit): os.path.exists(ck) and os.remove(ck)   # finished: the next start is a fresh run
    res = dict(n=N, partial=bool(a.max_tasks or a.time_limit), workers=a.workers, budget=a.budget, wall_s=wall, cpu_s=cpu, cores_used=cpu / wall,
               tasks=done_tasks[0], **tot, outcome_hist={str(k): v for k, v in sorted(hist.items())}, states_recorded=nrec[0])
    json.dump(res, open(os.path.join(out, "stats.json"), "w"), indent=1)
    print(f"system CPU busy per 15 s interval (%): {[round(x) for x in samples]}")
    print(f"N={N}: wall {wall:.1f}s, CPU {cpu:.1f}s, average {cpu / wall:.2f} cores busy ({a.workers} workers on {os.cpu_count()} hardware threads)")
    print(f"  throughput: {tot['runs'] / wall:.4g} runs per wall-second = {tot['runs'] / max(cpu, 1e-9):.4g} per CPU-second ({a.workers} workers)")
    print(f"  runs {tot['runs']:.4g}, full states {tot['full']:.4g}, pass the prunes {tot['pass']:.4g}  ->  {cpu / max(tot['runs'], 1) * 1e6:.2f} CPU-us per run")
    print(f"  flying (250): {len(fl)}, recorded states (outcome >= {a.thr}): {nrec[0]}, {done_tasks[0]} tasks")
    if a.db and not res["partial"]:
        import lazyimport
        n = lazyimport.store(a.db, prob, a.start_run, fl, res, a.fire)
        print(f"stored in {a.db}: run {a.start_run}, {n} flying machines (one per mirror orbit; period / displacement from umpost). Open BF results / BF post analysis (problem {prob.name}).", flush=True)


if __name__ == "__main__":
    main()
