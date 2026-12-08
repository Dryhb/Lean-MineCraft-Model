#!/usr/bin/env python3
"""Generic brute-force driver: runs the Runs of a Problem config (problem.toml) with a protocol worker (WORKER_PROTOCOL.md).
Same database schema, progress line, questions and Ctrl-C behaviour as pinhole/pinhole.py, so BF manage / BF results / BF extract work on it.

  bfdriver.py --problem problem/<name>/problem.toml [--start-run ID] [--only] [--workers N] [--chunk-sec S] [--est-sec S] [-y] [--db FILE]
  bfdriver.py --problem ... --status

Runs go in the config's list order from --start-run (default: first incomplete). After each run: results, estimate of the next one,
`Start run N? [y = start / n = cancel]`; n skips that run and every run depending on it. Runs whose engine is not a protocol engine
(umbrute -> pinhole.py) are skipped. The simulator is the worker's business; this file only enumerates, filters, batches and stores.

RANGE MODE (worker hello has "ranges": true, e.g. umshapes-c): the worker decodes and simulates whole index ranges itself (fast native
code) and returns one byte per index. The driver then re-runs on the Lean ground truth (engine `lean-generic`, umtest) every notable
result (byte >= dead_long except loop_in_place / pruned / out_of_world) and --check-frac of the others, like pinhole.py --engine c:
the stored outcome is Lean's (for dead states only the class is compared and the native gt is kept: the native gt is umbrute's
definition "nothing pending", the prototype Lean worker's is "blocks stop changing"). Differences: printed CRITICAL, table cmismatch.
out_of_world (leaving the [world] box) is native-only: Lean has no world box, it is not re-run."""
import argparse, base64, json, os, queue, random, subprocess, sys, tempfile, threading, time, zlib
import numpy as np   # per-byte work (histograms, notable scans, sampling) in C: a Python loop per index caps the driver at one core
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(os.path.dirname(HERE), "pinhole"))
import problems, prunes, chunkz
from pinhole import SCHEMA, fmt_n, fmt_t, gaps, complete, writer_lock   # same db schema and helpers as the pin-hole search
import shutil

MAX_CHUNK = 1 << 20
MAX_RANGE = 1 << 24   # range workers with sparse replies: the Python side costs nothing per index, so big chunks
SCHEMA2 = "CREATE TABLE IF NOT EXISTS traces(run INTEGER, idx INTEGER, data BLOB, PRIMARY KEY(run, idx));"


def open_db(path):
    import sqlite3
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    db = sqlite3.connect(path, timeout=60, check_same_thread=False)
    db.execute("PRAGMA journal_mode=WAL"); db.execute("PRAGMA synchronous=NORMAL"); db.executescript(SCHEMA + SCHEMA2); return db


# ---------------------------------------------------------------- worker
class Worker:
    TIMEOUT = 600.0   # seconds without an answer -> the worker is killed and the run stops (results so far are kept); --worker-timeout

    def __init__(s, cmd, cfgfile, log):
        s.proc = subprocess.Popen(cmd + ["--config", cfgfile], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log, text=True, bufsize=1,
                                  cwd=HERE, start_new_session=True)   # own session: Ctrl-C reaches only the driver
        s.lines = queue.Queue()   # a reader thread: a hung worker cannot block the driver for ever
        threading.Thread(target=lambda: ([s.lines.put(l) for l in s.proc.stdout], s.lines.put("")), daemon=True).start()
        s.hello = s.recv()
        if s.hello.get("op") != "hello" or s.hello.get("protocol") != problems.PROTOCOL: raise RuntimeError(f"bad worker hello: {s.hello}")

    def recv(s):
        try: l = s.lines.get(timeout=s.TIMEOUT)
        except queue.Empty:
            s.proc.kill(); raise RuntimeError(f"worker gave no answer for {s.TIMEOUT:g} s: killed (raise --worker-timeout for slow workers)")
        if not l: raise RuntimeError("worker died (see bfdriver.log)")
        m = json.loads(l)
        if m.get("op") == "error": raise RuntimeError("worker: " + m.get("msg", "?"))
        return m

    def call(s, m):
        s.proc.stdin.write(json.dumps(m) + "\n"); s.proc.stdin.flush(); return s.recv()

    def close(s):
        try: s.proc.stdin.write('{"op": "quit"}\n'); s.proc.stdin.flush(); s.proc.wait(5)
        except Exception: s.proc.kill()


# ---------------------------------------------------------------- per-run logic (thread-safe, pure)
class RunLogic:
    def __init__(s, prob, run):
        s.prob, s.run, s.c = prob, run, prob.runs[run]; c = s.c
        s.st = {a: problems.parse_block(c["blocks"][a]) for a in c["alphabet"]}
        s.new = set(c.get("new", [])) if c.get("depends") else None
        s.varlen = c["geometry"]["encoding"] == "varlen-base-k" and not c["geometry"].get("trailing_air", False)
        bad = prunes.usable(c)
        if bad: raise SystemExit(f"run {run}: prunes not usable by the generic driver: {bad}")
        s.prunes = [prunes.PRUNES[p][1] for p in c.get("prune", []) if p in prunes.PRUNES]   # the others are native (range worker)
        C = prob.codes; s.C = C; s.DL = C.get("dead_long", 240); s.WIN = C.get("win", 254)
        s.BYTE = {"flying": C.get("flying", 250), "loop": C.get("loop_in_place", 251), "undecided": C.get("undecided", 252), "oos": C.get("out_of_scope", 253)}
        w = c["win"]; s.kind = w.get("kind", "flying"); s.min_gt = int(w.get("min_gt", 0))
        s.hook = problems.load_hook(w["hook"]) if s.kind == "custom" else None
        s.trace = "trace" in c.get("record", []); s.trace_limit = int(w.get("trace_limit", 100))
        s.budget = dict(c.get("budget", {})) if c["geometry"].get("kind") not in ("shapes", "cube") else {}

    def keep(s, codes):
        if s.new is not None and not any(x in s.new for x in codes): return False
        st = [s.st[x] for x in codes]
        if s.varlen and st[-1][0] == "air": return False
        if s.budget and any(codes.count(x) > k for x, k in s.budget.items()): return False   # [budget]: at most k blocks of code x
        return all(f(s.c, st) for f in s.prunes)

    def judge(s, idx, codes, out, gt, info):
        """-> (byte, special row or None, win)"""
        if out == "dead": b = gt if 0 <= gt < s.DL else s.DL
        elif out in s.BYTE: b = s.BYTE[out]
        else: raise RuntimeError(f"unknown outcome {out}")
        rec = {"run": s.run, "idx": idx, "codes": codes, "outcome": out, "gt": gt, "info": info}
        win = (s.kind == "flying" and out == "flying") or (s.kind == "dead" and out == "dead" and gt >= s.min_gt) or (s.kind == "custom" and bool(s.hook(rec)))
        tower = ".".join(codes); sp = None
        if out == "flying": sp = (s.run, idx, tower, s.BYTE["flying"], -1, info)
        elif win: sp = (s.run, idx, tower, s.WIN, gt, (info + " " if info else "") + f"win:{s.kind}" + (f" outcome={out}" if out != "dead" else ""))
        elif out in ("undecided", "oos") or (out == "dead" and b == s.DL): sp = (s.run, idx, tower, b, gt, info)
        return b, sp, win


def params(prob, run, hello):
    c = prob.runs[run]
    return {"run_hash": problems.run_hash(c), "engine": c.get("model", {}).get("engine"), "worker": hello.get("engine"), "worker_version": hello.get("version"),
            "version": c.get("model", {}).get("version", ""), "driver": "bfdriver", "k": len(c["alphabet"]), "lmax": c.get("lmax"), "tmax": c["win"].get("tmax"),
            "y0": c["origin"][1], "config": {k: v for k, v in c.items() if k != "blocks"}}


def ensure_run(db, run, p, total):
    fake = problems.ENGINES.get(p["engine"], {}).get("fake", False)
    for r, par in db.execute("SELECT run, params FROM runs WHERE run<>?", (run,)):
        eng = json.loads(par or "{}").get("engine")   # pinhole.py runs store no engine: real (umbrute)
        if problems.ENGINES.get(eng, {}).get("fake", False) != fake:
            sys.exit(f"run {run} uses engine {p['engine']} ({'FAKE' if fake else 'real'} results) but run {r} of this database was made with "
                     f"{eng or 'umbrute (pinhole.py)'} ({'real' if fake else 'FAKE'} results): never mix them in one db. Use another --db / [results].db.")
    row = db.execute("SELECT params FROM runs WHERE run=?", (run,)).fetchone()
    if row is None:
        db.execute("INSERT INTO runs(run, params, raw_total) VALUES(?,?,?)", (run, json.dumps(p), total)); db.commit(); return
    old = json.loads(row[0])
    if old.get("run_hash") != p["run_hash"]:
        sys.exit(f"run {run} in the database was made with another definition (run hash {old.get('run_hash')} != {p['run_hash']}).\n"
                 f"Restore that definition, give the run a new id, or use another --db.")


def start_workers(prob, run, n, log, recheck=False):
    """n workers of the run's engine; recheck: range workers also get a Lean ground-truth worker each (w.lean, lean-generic)."""
    cfg = problems.worker_config(prob, run); d = tempfile.mkdtemp(prefix="bfdriver_"); f = os.path.join(d, f"run{run}.json"); json.dump(cfg, open(f, "w"))
    cmd = problems.engine_command(prob.runs[run])
    try:
        ws = [Worker(cmd, f, log) for _ in range(n)]
        for w in ws: w.lean = Worker(problems.ENGINES["lean-generic"]["command"], f, log) if recheck and w.hello.get("ranges") else None
        return ws
    finally: shutil.rmtree(d, ignore_errors=True)   # workers read --config at start (hello received): the file is not needed after


class Recheck:
    """range mode: Lean re-runs of the notable bytes + a random fraction of the rest (see the module doc)."""
    def __init__(s, prob, run, L, frac):
        s.prob, s.run, s.L, s.frac = prob, run, L, frac; C = prob.codes
        s.skip = {C.get("loop_in_place", 251), C.get("pruned", 255), C.get("out_of_world", 249)}; s.oow = C.get("out_of_world", 249); s.pr = C.get("pruned", 255)
        o = prob.runs[run]["origin"]; s.o = o

    def item(s, idx):
        """[idx, tokens, {blocks (world coords), trigger_line}] for the Lean worker."""
        p = s.prob; o = s.o
        bl = [[x + o[0], y + o[1], z + o[2], n, pr] for x, y, z, n, pr in p.state(s.run, idx)]
        t = p.trigger_at(s.run, idx); tl = None if not t else f"{t['kind']} {t['at'][0] + o[0]} {t['at'][1] + o[1]} {t['at'][2] + o[2]}"
        return [idx, p.decode(s.run, idx), {"blocks": bl, "trigger_line": tl}]

    def sparse(s, lean, lo, hi, m):
        """Recheck.__call__ for a range worker that already picked the bytes to re-run: m["forced"] / m["cand"] = [[offset, byte], ...] (notable / sampled), m["oow"] = offsets
        of out_of_world bytes -> (rows, forced, sampled, mismatches, {offset: new byte})."""
        byte = {i: b for i, b in m["forced"] + m["cand"]}; idxs = [lo + i for i, _ in m["forced"] + m["cand"]]
        sp, mism, ch = [], [], {}
        if idxs:
            r = lean.call({"op": "sim", "items": [s.item(i) for i in idxs]})
            for idx, out, gt, info in r["results"]:
                cb = byte[idx - lo]; codes = s.prob.decode(s.run, idx)
                b, row, _ = s.L.judge(idx, codes, out, int(gt), info or "")
                if s.cls(b) != s.cls(cb): mism.append((idx, cb, b))
                elif s.cls(b) == "dead": b = cb; row = None if cb < s.L.DL else row   # keep the native gt (umbrute's definition)
                if b != cb: ch[idx - lo] = b
                if row: sp.append(row)
        for i in m["oow"]: sp.append((s.run, lo + i, ".".join(s.prob.decode(s.run, lo + i)), s.oow, -1, "native only: left the world box"))
        return sp, len(m["forced"]), len(m["cand"]), mism, ch

    def cls(s, b): return "dead" if b <= s.L.DL else b

    def __call__(s, lean, lo, hi, data):
        """-> (special rows, forced, sampled, mismatches [(idx, c, lean)]); data (bytearray) is updated in place."""
        a = np.frombuffer(bytes(data), dtype=np.uint8)
        nb = (a >= s.L.DL) & ~np.isin(a, list(s.skip))
        forced = (np.flatnonzero(nb) + lo).tolist(); fs = set(forced)
        rng = np.random.default_rng([lo, hi]); k = int(rng.binomial(hi - lo, s.frac))
        pick = rng.choice(hi - lo, size=min(k, hi - lo), replace=False) if k else []
        cand = [lo + int(i) for i in pick if lo + int(i) not in fs and a[i] not in (s.oow, s.pr)]   # Lean does not prune: never compare pruned bytes
        sp, mism = [], []
        if forced or cand:
            m = lean.call({"op": "sim", "items": [s.item(i) for i in forced + cand]})
            for idx, out, gt, info in m["results"]:
                cb = data[idx - lo]; codes = s.prob.decode(s.run, idx)
                b, row, _ = s.L.judge(idx, codes, out, int(gt), info or "")
                if s.cls(b) != s.cls(cb): mism.append((idx, cb, b))
                elif s.cls(b) == "dead": b = cb; row = None if cb < s.L.DL else row   # keep the native gt (umbrute's definition)
                data[idx - lo] = b
                if row: sp.append(row)
        for i in np.flatnonzero(np.frombuffer(bytes(data), dtype=np.uint8) == s.oow):   # native-only notable bytes (not re-run): out_of_world
            i = int(i); sp.append((s.run, lo + i, ".".join(s.prob.decode(s.run, lo + i)), s.oow, -1, "native only: left the world box"))
        return sp, len(forced), len(cand), mism


def draw(done, total, att_s, raw_s, eta):
    w = 30; f = done / total if total else 1; bar = "#" * int(w * f) + "-" * (w - int(w * f))
    sys.stdout.write(f"\r    [{bar}] {100 * f:5.1f}%  {fmt_n(done)}/{fmt_n(total)} idx  {fmt_n(att_s)} att/s  ETA {fmt_t(eta)}   "); sys.stdout.flush()


def execute_run(db, prob, run, a, log):
    L = RunLogic(prob, run); c = L.c; total = problems.raw_space(c)
    workers = start_workers(prob, run, a.workers, log, recheck=True); h = workers[0].hello; RC = Recheck(prob, run, L, a.check_frac) if h.get("ranges") else None
    ensure_run(db, run, params(prob, run, h), total)
    todo = gaps(db, run, total); done0 = total - sum(hh - ll for ll, hh in todo)
    lock, stop, err, results = threading.Lock(), threading.Event(), [], queue.Queue()
    print(f"\n=== Run {run} ({prob.name}): blocks {c['alphabet']}, new {c.get('new') if c.get('depends') else '-'}, {problems.n_slots(c)} slots, "
          f"engine {c['model'].get('engine')} (worker {h.get('engine')} {h.get('version')}), win {L.kind}")
    print(f"    raw index space {fmt_n(total)}" + (f", already done {100 * done0 / total:.1f}% (resuming)" if done0 else ""))

    def take(n):
        with lock:
            if not todo: return None
            lo, hi = todo[0]; hi2 = min(hi, lo + n)
            if hi2 == hi: todo.pop(0)
            else: todo[0][0] = hi2
            return lo, hi2

    def loop(w):
        size = 64
        try:
            while not stop.is_set():
                j = take(size)
                if j is None: break
                lo, hi = j; t0 = time.time()
                if RC:
                    m = w.call({"op": "range", "lo": lo, "hi": hi, "frac": RC.frac})
                    if "z" in m:   # sparse reply (worker did the zlib / histogram work in its own process): no per-byte Python work here
                        blob = base64.b64decode(m["z"]); sp, nf, ns, mism, ch = RC.sparse(w.lean, lo, hi, m)
                        if ch:   # Lean changed bytes (rare): patch the chunk
                            n_, offs, vals = chunkz.sparse(blob); vals = vals.copy(); pos = np.searchsorted(offs, np.array(list(ch), np.int64))   # Lean compares simulated (stored) bytes only
                            vals[pos] = np.array(list(ch.values()), np.uint8); blob = chunkz.pack_sparse(n_, offs, vals)
                            bc = np.bincount(vals, minlength=256); bc[255] += n_ - len(vals); hist = {int(k): int(v) for k, v in enumerate(bc) if v}
                        else: hist = {int(k): v for k, v in m["hist"].items()}
                        wins = sum(1 for r in sp if r[3] == L.BYTE["flying"])
                        results.put(((lo, hi), (blob, hist), sp, [], m.get("ms", 0), m.get("nsim", hi - lo), wins, (nf, ns, mism)))
                        el = time.time() - t0; size = int(min(h.get("max_range", MAX_RANGE), max(16, size * min(4.0, a.chunk_sec / max(el, 0.01))))); continue
                    data = bytearray(base64.b64decode(m["data"]))
                    if len(data) != hi - lo: raise RuntimeError("range worker returned another number of bytes")
                    sp, nf, ns, mism = RC(w.lean, lo, hi, data)
                    wins = sum(1 for r in sp if r[3] == L.BYTE["flying"])
                    results.put(((lo, hi), bytes(data), sp, [], m.get("ms", 0), m.get("nsim", hi - lo), wins, (nf, ns, mism)))
                    el = time.time() - t0; size = int(min(MAX_CHUNK, max(16, size * min(4.0, a.chunk_sec / max(el, 0.01))))); continue
                data = bytearray([prob.codes.get("pruned", 255)]) * (hi - lo); items = []
                for i in range(lo, hi):
                    cd = prob.decode(run, i)
                    if L.keep(cd): items.append([i, cd])
                sp, tr, ms, wins = [], [], 0, 0
                if items:
                    m = w.call({"op": "sim", "items": items}); ms = m.get("ms", 0); cod = dict((i, cd) for i, cd in items)
                    if len(m["results"]) != len(items): raise RuntimeError("worker returned another number of results")
                    for idx, out, gt, info in m["results"]:
                        b, row, win = L.judge(idx, cod[idx], out, int(gt), info or "")
                        data[idx - lo] = b
                        if row: sp.append(row)
                        if win:
                            wins += 1
                            if L.trace:
                                with lock:
                                    ok = L.trace_left > 0; L.trace_left -= ok
                                if ok: tr.append((idx, w.call({"op": "trace", "idx": idx, "codes": cod[idx], "ticks": L.c["win"].get("tmax", 400)})["trace"]))
                results.put(((lo, hi), bytes(data), sp, tr, ms, len(items), wins, None))
                el = time.time() - t0; size = int(min(MAX_CHUNK, max(16, size * min(4.0, a.chunk_sec / max(el, 0.01)))))
        except Exception as e:
            err.append(f"{type(e).__name__}: {e}"); stop.set()
        finally:
            results.put(None)

    row = db.execute("SELECT done_raw, sim, busy_ms, hist FROM runs WHERE run=?", (run,)).fetchone()
    done, sim, busy, hist = row[0], row[1], row[2], {int(k): v for k, v in json.loads(row[3]).items()}
    L.trace_left = L.trace_limit - db.execute("SELECT COUNT(*) FROM traces WHERE run=?", (run,)).fetchone()[0]
    threads = [threading.Thread(target=loop, args=(w,), daemon=True) for w in workers]
    for t in threads: t.start()
    alive, t0, s_done, s_sim, last, rate, interrupted, wins = len(threads), time.time(), 0, 0, 0, [], False, 0

    lastc = [time.time()]

    def store(r):
        nonlocal done, sim, busy, s_done, s_sim, wins
        (lo, hi), data, sp, tr, ms, nsim, nw, chk = r
        if isinstance(data, tuple): blob, hc = data   # sparse range reply: (zlib blob, histogram) made by the worker
        else:
            bc = np.bincount(np.frombuffer(data, dtype=np.uint8), minlength=256); hc = {int(v): int(bc[v]) for v in np.flatnonzero(bc)}; blob = zlib.compress(data, 6)
        for v, n in hc.items(): hist[v] = hist.get(v, 0) + n
        done += hi - lo; sim += nsim; busy += ms; s_done += hi - lo; s_sim += nsim; wins += nw
        if True:   # one transaction per ~0.5 s (a commit per chunk was the driver's bottleneck: ~1800 chunks/s once the workers are fast)
            db.execute("INSERT INTO chunks VALUES(?,?,?,?)", (run, lo, hi, blob))
            db.executemany("INSERT OR REPLACE INTO special VALUES(?,?,?,?,?,?)", sp)
            db.executemany("INSERT OR REPLACE INTO traces VALUES(?,?,?)", [(run, i, zlib.compress(json.dumps(t).encode(), 6)) for i, t in tr])
            db.execute("UPDATE runs SET done_raw=?, sim=?, busy_ms=?, hist=? WHERE run=?", (done, sim, busy, json.dumps(hist), run))
            if chk:
                nf, ns, mism = chk
                db.execute("INSERT OR IGNORE INTO ccheck(run) VALUES(?)", (run,))
                db.execute("UPDATE ccheck SET forced=forced+?, sampled=sampled+?, mismatches=mismatches+? WHERE run=?", (nf, ns, len(mism), run))
                db.executemany("INSERT OR REPLACE INTO cmismatch VALUES(?,?,?,?)", [(run, i, cb, lb) for i, cb, lb in mism])
        if time.time() - lastc[0] >= 0.5 or (chk and chk[2]): db.commit(); lastc[0] = time.time()
        if chk and chk[2]:
            for i, cb, lb in chk[2]: print(f"\n    CRITICAL: native/Lean mismatch run {run} idx {i}: native {cb}, Lean {lb} (Lean kept, table cmismatch)", flush=True)
    try:
        while alive:
            r = results.get()
            if r is None: alive -= 1; continue
            store(r); now = time.time()
            if now - last >= 0.25:
                last = now; rate.append((now, s_done)); rate = [x for x in rate if now - x[0] <= 15]
                rr = (s_done - rate[0][1]) / max(now - rate[0][0], 1e-9) if len(rate) > 1 else 0
                draw(done, total, s_sim / max(now - t0, 1e-9), rr, (total - done) / rr if rr > 0 else None)
    except KeyboardInterrupt:
        interrupted = True; stop.set(); print("\n    Ctrl-C: finishing the chunks in flight and saving ...")
        while alive:
            r = results.get()
            if r is None: alive -= 1; continue
            store(r)
    finally:
        for w in workers:
            w.close()
            if getattr(w, "lean", None): w.lean.close()
        with db: db.execute("UPDATE runs SET wall=wall+? WHERE run=?", (time.time() - t0, run))
    if err: sys.exit(f"\nERROR: {err[0]}")
    draw(done, total, 0, 0, 0); print()
    if interrupted: print(f"    paused at {100 * done / total:.1f}%. Start the program again to resume."); return False
    report(db, prob, run, wins)
    return True


def report(db, prob, run, wins=None):
    r = db.execute("SELECT raw_total, done_raw, sim, busy_ms, wall, hist FROM runs WHERE run=?", (run,)).fetchone()
    tot, done, sim, busy, wall, hist = r[0], r[1], r[2], r[3], r[4], {int(k): v for k, v in json.loads(r[5]).items()}
    C = prob.codes; nm = {v: k for k, v in C.items() if isinstance(v, int)}
    fly = db.execute("SELECT tower, idx FROM special WHERE run=? AND code=? ORDER BY idx", (run, C.get("flying", 250))).fetchall()
    nwin = db.execute("SELECT COUNT(*) FROM special WHERE run=? AND code=?", (run, C.get("win", 254))).fetchone()[0]
    print(f"--- Results of run {run} ---")
    print(f"  FLYING MACHINES FOUND: {len(fly)}" + ("   <<<<<<<<" if fly else ""))
    for t, i in fly[:20]: print(f"     {t}   [{i}]")
    if prob.runs[run]["win"].get("kind") != "flying": print(f"  WIN ({prob.runs[run]['win'].get('kind')}): {nwin} state(s) (table special, code {C.get('win', 254)})")
    dead = sum(v for k, v in hist.items() if k < C.get("dead_long", 240))
    print(f"  attempts simulated {fmt_n(sim)} (skipped by new / prunes: {fmt_n(done - sim)} of {fmt_n(done)} raw indices)")
    print("  outcome: dead " + fmt_n(dead) + "".join(f", {nm.get(k, k)} {fmt_n(v)}" for k, v in sorted(hist.items()) if k >= C.get("dead_long", 240) and k != C.get("pruned", 255)))
    if busy: print(f"  speed: {sim / (busy / 1000):,.1f} attempts/s per worker (worker CPU), {sim / max(wall, 1e-9):,.1f} att/s overall wall")
    ck = db.execute("SELECT forced, sampled, mismatches FROM ccheck WHERE run=?", (run,)).fetchone()
    if ck: print(f"  native engine checks (Lean umtest = ground truth): {ck[0]:,} notable results re-run, {ck[1]:,} random others re-run, MISMATCHES {ck[2]}"
                 + ("   <<<< CRITICAL, see table cmismatch" if ck[2] else ""))


def estimate(prob, run, a, log, done_raw=0):
    """all workers for --est-sec on random kept indices -> (attempts, seconds, keep fraction, s per attempt per worker)."""
    L = RunLogic(prob, run); total = problems.raw_space(L.c); rng = random.Random(run)
    if problems.ENGINES.get(L.c["model"].get("engine"), {}).get("ranges"):   # native range worker: time random ranges (no Lean re-runs)
        ws = start_workers(prob, run, a.workers, log); stats = []; end = time.time() + a.est_sec
        def go(w):
            n = el = 0; r = random.Random(id(w))
            while time.time() < end:
                lo = r.randrange(max(1, total - 2000)); t = time.time(); w.call({"op": "range", "lo": lo, "hi": min(total, lo + 2000)}); el += time.time() - t; n += min(total, lo + 2000) - lo
            stats.append((n, el))
        th = [threading.Thread(target=go, args=(w,)) for w in ws]
        for t in th: t.start()
        for t in th: t.join()
        for w in ws: w.close()
        n = sum(x[0] for x in stats); el = sum(x[1] for x in stats); per = el / n if n else 0
        att = total - done_raw; return att, att * per / max(1, a.workers), 1.0, per
    sampled = kept = 0
    for _ in range(4000):
        i = rng.randrange(total); sampled += 1; kept += L.keep(prob.decode(run, i))
    frac = kept / sampled
    ws = start_workers(prob, run, a.workers, log); stats = []; end = time.time() + a.est_sec

    def go(w):
        n = el = 0; r = random.Random(id(w))
        while time.time() < end:
            items = []
            while len(items) < 4:
                i = r.randrange(total); cd = prob.decode(run, i)
                if L.keep(cd): items.append([i, cd])
                if not frac: break
            if not items: break
            t = time.time(); w.call({"op": "sim", "items": items}); el += time.time() - t; n += len(items)
        stats.append((n, el))
    th = [threading.Thread(target=go, args=(w,)) for w in ws]
    for t in th: t.start()
    for t in th: t.join()
    for w in ws: w.close()
    n = sum(x[0] for x in stats); el = sum(x[1] for x in stats); per = el / n if n else 0
    att = (total - done_raw) * frac; return att, att * per / max(1, a.workers), frac, per


def ask(db, prob, run, a, log):
    c = prob.runs[run]; total = problems.raw_space(c); row = db.execute("SELECT done_raw FROM runs WHERE run=?", (run,)).fetchone(); dr = row[0] if row else 0
    print(f"\nNext: run {run} (blocks {c['alphabet']}, new {c.get('new') if c.get('depends') else '-'}, engine {c['model'].get('engine')})")
    try:
        att, sec, frac, per = estimate(prob, run, a, log, dr)
        print(f"  raw index space {fmt_n(total)}" + (f", {fmt_n(total - dr)} left" if dr else "") + f"; ~{100 * frac:.2g}% survive new / prunes")
        print(f"  estimate: ~{fmt_n(att)} attempts, ~{fmt_t(sec)} on {a.workers} workers (measured with all {a.workers} workers for {a.est_sec:g} s: {per * 1e6:,.0f} us/attempt/worker)")
    except Exception as e: print(f"  estimate failed: {e}")
    if a.yes: print(f"  -y: starting run {run} without asking"); return True
    try: ans = input(f"  Start run {run}? [y = start / n = cancel] ").strip().lower()
    except EOFError: ans = "n"
    return ans in ("y", "yes")


def status(db, prob):
    for r, c in prob.runs.items():
        s = db.execute("SELECT done_raw, raw_total, params FROM runs WHERE run=?", (r,)).fetchone()
        eng = c["model"].get("engine"); dr = problems.ENGINES.get(eng, {}).get("driver")
        print(f"run {r}: engine {eng}" + ("" if dr == "bfdriver" else f" (driver {dr}: not this program)") + ": " +
              ("not started" if not s else f"{100 * s[0] / s[1]:.1f}% of {fmt_n(s[1])} raw indices" + ("" if json.loads(s[2]).get("run_hash") in (None, problems.run_hash(c)) else "  DEFINITION CHANGED (run hash differs)")))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--problem", required=True); ap.add_argument("--db"); ap.add_argument("--start-run", type=int, default=0)
    ap.add_argument("--only", action="store_true", help="run only --start-run"); ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--chunk-sec", type=float, default=0.5); ap.add_argument("--est-sec", type=float, default=3.0)
    ap.add_argument("-y", "--yes", action="store_true"); ap.add_argument("--status", action="store_true")
    ap.add_argument("--worker-timeout", type=float, default=Worker.TIMEOUT, help="seconds a worker may take to answer one batch")
    ap.add_argument("--check-frac", type=float, default=1e-6, help="range mode: fraction of the non-notable indices re-run on Lean umtest (notable ones always are)")
    a = ap.parse_args(); Worker.TIMEOUT = a.worker_timeout
    prob = problems.load(a.problem); db_path = a.db or prob.db
    if not db_path: sys.exit("no results db: set [results].db in the problem or pass --db")
    db = open_db(db_path)
    if a.status: return status(db, prob)
    _lock = writer_lock(db_path)
    log = open(os.path.join(os.path.dirname(os.path.abspath(db_path)), "bfdriver.log"), "ab")
    order = [r["id"] for r in prob.raw.get("run", [])]
    runnable = [r for r in order if problems.ENGINES.get(prob.runs[r]["model"].get("engine"), {}).get("driver") == "bfdriver"]
    for r in order:
        if r not in runnable: print(f"(run {r}: engine {prob.runs[r]['model'].get('engine')} is not run by this driver, skipped)")
    if a.start_run and a.start_run not in runnable: sys.exit(f"run {a.start_run} is not runnable here")
    todo = runnable[runnable.index(a.start_run):] if a.start_run else [r for r in runnable if not complete(db, r)]
    if a.only: todo = todo[:1]
    if not todo: print("All runs are complete."); return status(db, prob)
    print(f"problem {prob.name}, database {db_path}, {a.workers} workers")
    skipped, first = set(), True
    for r in todo:
        if complete(db, r): print(f"\n(run {r} is already complete in the database, skipping)"); continue
        deps = set(prob.runs[r].get("depends", []))
        if deps & skipped: print(f"\n(run {r} depends on cancelled run(s) {sorted(deps & skipped)}: skipped)"); skipped.add(r); continue
        why = problems.ENGINES[prob.runs[r]["model"]["engine"]]["check"](prob.runs[r])
        if why: print(f"\n(run {r}: the engine cannot run it: {'; '.join(why)}; skipped)"); skipped.add(r); continue
        if not first and not ask(db, prob, r, a, log): print("  cancelled: skipping it and the runs depending on it"); skipped.add(r); continue
        first = False
        if not execute_run(db, prob, r, a, log): return
    print("\nDone / exiting. `--status` shows everything in the database.")


if __name__ == "__main__":
    main()
