#!/usr/bin/env python3
"""Pin-hole-1 vertical brute force (Proof_projects.txt part 3), runs 1-8. See README.md next to this file.

Column: P0 (piston up) / S1 (sticky down) / tower of blocks going up. Trigger: 1 gt redstone pulse under P0.
Each attempt (tower) is simulated by the Lean engine (`umbrute`, persistent worker processes, batches of raw indices).
`--engine c`: the locked C engine (ai/flat/c/umflat) computes each batch and `umbrute` (ground truth) re-runs every
notable result plus a random fraction (`--check-frac`) of the others; the stored value is always umbrute's (README).
Results are saved in SQLite so a stopped or crashed search resumes (loses at most the chunks in flight, ~1 s).
"""
import argparse, json, math, os, queue, random, sqlite3, subprocess, sys, threading, time, zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent.parent / "lean"
BIN = LEAN / ".lake/build/bin/umbrute"
CBIN_A = HERE.parent.parent / "flat/c/umpinhole"   # C engine, split build engine/ + drv_pinhole.c (byte-identical to the locked umflat: compare_split.py)
CBIN_X = HERE.parent.parent / "flat/c/umpinhole_x"  # same + series C and fixlen (drv_pinhole_x.c), engine umflat-cx
CBIN = CBIN_A

# series C (runs 9-10): every block of the engine in every orientation, no air = alphabet C of problem/pinhole_c, same digit order
ALPHA = {"A": ["od", "ou", "nb", "gl", "la", "ss"], "B": ["od", "ou", "pu", "ai", "pd", "rs", "nb"],
         "C": ["sa", "gl", "rs", "sl", "ho", "nb", "la"] + [f"tc_{d}" for d in "nesw"] + [f"{b}_{d}" for b in ("ob", "pi", "sp") for d in "neswud"]
              + [f"tr_{d}{h}{o}" for d in "nesw" for h in "bt" for o in "co"]}
LONG = {"od": "observer down", "ou": "observer up", "nb": "note block", "gl": "glass", "la": "lamp", "ss": "sandstone",
        "pu": "piston up", "ai": "air", "pd": "piston down", "rs": "redstone block"}
# run -> (series, k = alphabet size, new digits: a tower must contain one, so run i never repeats run i-1)
RUNS = {1: ("A", 2, [0, 1]), 2: ("A", 4, [2, 3]), 3: ("A", 5, [4]), 4: ("A", 6, [5]),
        5: ("B", 4, [2, 3]), 6: ("B", 5, [4]), 7: ("B", 6, [5]), 8: ("B", 7, [6]),
        9: ("C", 45, list(range(45))), 10: ("C", 45, list(range(45)))}
SERIES_ARG = {"A": "0", "B": "1", "C": "2"}   # first argument of umbrute / umpinhole_x
C_RUNS = {9: (2, 0), 10: (3, 3)}              # series C: run -> (lmax, fixlen: n = exactly n blocks, index = n base-k digits; 0 = heights 1..lmax)
SKIP, DEAD_LONG, FLY, LOOP, TIMEOUT, OOS, C_OVF = 255, 240, 250, 251, 252, 253, 254   # 254: C box/array overflow
SPECIAL_NAME = {DEAD_LONG: "dead after >= 240 gt", FLY: "FLYING MACHINE", LOOP: "loops in place", TIMEOUT: "undecided (tmax)", OOS: "out of scope"}
MAX_CHUNK = 1 << 22

SCHEMA = """
CREATE TABLE IF NOT EXISTS runs(run INTEGER PRIMARY KEY, params TEXT, raw_total INTEGER, done_raw INTEGER DEFAULT 0,
  sim INTEGER DEFAULT 0, busy_ms INTEGER DEFAULT 0, wall REAL DEFAULT 0, hist TEXT DEFAULT '{}');
CREATE TABLE IF NOT EXISTS chunks(run INTEGER, lo INTEGER, hi INTEGER, data BLOB, PRIMARY KEY(run, lo)) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS special(run INTEGER, idx INTEGER, tower TEXT, code INTEGER, gt INTEGER, info TEXT, PRIMARY KEY(run, idx));
CREATE TABLE IF NOT EXISTS ccheck(run INTEGER PRIMARY KEY, forced INTEGER DEFAULT 0, sampled INTEGER DEFAULT 0, mismatches INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS cmismatch(run INTEGER, idx INTEGER, c_code INTEGER, lean_code INTEGER, PRIMARY KEY(run, idx));
"""


def params(run, a):
    s, k, new = RUNS[run]
    if s == "C":
        return {"series": s, "k": k, "new": new, "lmax": C_RUNS[run][0], "fixlen": C_RUNS[run][1], "tmax": a.tmax, "y0": a.y0, "filter": 1, "s1": False}
    return {"series": s, "k": k, "new": new, "lmax": 11 if s == "A" else a.lmax_b, "tmax": a.tmax, "y0": a.y0, "filter": 1, "s1": not a.no_s1_prune}


def raw_total(p):
    if p.get("fixlen"): return p["k"] ** p["fixlen"]
    return sum(p["k"] ** l for l in range(1, p["lmax"] + 1))


def decode(p, idx):
    """raw index -> digit list (bottom block first, y = y0+2+i)."""
    L = p.get("fixlen") or 1
    while not p.get("fixlen") and idx >= p["k"] ** L:
        idx -= p["k"] ** L
        L += 1
    d = []
    for _ in range(L):
        d.append(idx % p["k"]); idx //= p["k"]
    return d


def encode(p, d):
    k = p["k"]
    if p.get("fixlen"): return sum(x * k ** i for i, x in enumerate(d))
    return sum(k ** l for l in range(1, len(d))) + sum(x * k ** i for i, x in enumerate(d))


def tower_name(p, d):
    return ".".join(ALPHA[p["series"]][x] for x in d)


def fmt_t(sec):
    if sec is None or sec == float("inf"): return "?"
    sec = int(sec)
    return f"{sec // 86400}d{sec % 86400 // 3600:02d}h" if sec >= 86400 else f"{sec // 3600}:{sec % 3600 // 60:02d}:{sec % 60:02d}"


def fmt_n(n):
    return f"{n:.3g}" if n >= 1e5 else f"{int(n):,}"


# ---------------------------------------------------------------- database
def writer_lock(path):
    """exclusive lock <db>.lock held while this process writes: a second search (pinhole.py or bfdriver.py) on the same db exits
    instead of colliding on the same chunks. Released by the OS when the process ends (also on crash / kill)."""
    import fcntl
    f = open(path + ".lock", "a+")
    try: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        f.seek(0); sys.exit(f"another search is writing {path} (pid {f.read().strip() or '?'}); stop it first")
    f.seek(0); f.truncate(); f.write(str(os.getpid())); f.flush()
    return f   # keep a reference for the lifetime of the process


def open_db(path):
    db = sqlite3.connect(path, timeout=60, check_same_thread=False)
    db.execute("PRAGMA journal_mode=WAL"); db.execute("PRAGMA synchronous=NORMAL")
    db.executescript(SCHEMA)
    return db


def ensure_run(db, run, p):
    row = db.execute("SELECT params FROM runs WHERE run=?", (run,)).fetchone()
    if row is None:
        db.execute("INSERT INTO runs(run, params, raw_total) VALUES(?,?,?)", (run, json.dumps(p), raw_total(p)))
        db.commit()
    elif {k: v for k, v in json.loads(row[0]).items() if k != "s1"} != {k: v for k, v in p.items() if k != "s1"}:   # s1 only skips non-flyers: mixing is harmless
        sys.exit(f"run {run} in the database was made with other settings:\n  db  {row[0]}\n  now {json.dumps(p)}\n"
                 f"Use the same --tmax/--y0/--lmax-b, or choose another --db.")


def done_intervals(db, run):
    iv, last = [], 0
    for lo, hi in db.execute("SELECT lo, hi FROM chunks WHERE run=? ORDER BY lo", (run,)):
        if iv and lo <= iv[-1][1]: iv[-1][1] = max(iv[-1][1], hi)
        else: iv.append([lo, hi])
    return iv


def gaps(db, run, total):
    out, pos = [], 0
    for lo, hi in done_intervals(db, run):
        if lo > pos: out.append([pos, lo])
        pos = max(pos, hi)
    if pos < total: out.append([pos, total])
    return out


def run_state(db, run):
    r = db.execute("SELECT done_raw, raw_total FROM runs WHERE run=?", (run,)).fetchone()
    return r  # None if never started


def complete(db, run):
    r = run_state(db, run)
    return bool(r) and r[0] >= r[1]


# ---------------------------------------------------------------- worker processes
def cfg_args(p):
    return [SERIES_ARG[p["series"]], str(p["k"]), str(sum(1 << d for d in p["new"])),
            str(p["lmax"]), str(p["tmax"]), str(p["y0"]), "1" if p.get("s1") else "0"] + ([str(p["fixlen"])] if p.get("fixlen") else [])


def histogram(data):
    import numpy as np
    c = np.bincount(np.frombuffer(data, np.uint8), minlength=256)
    return {int(v): int(c[v]) for v in np.flatnonzero(c)}


class Worker:
    def __init__(self, p, log):
        a = [str(BIN)] + cfg_args(p)
        self.proc = subprocess.Popen(a, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log, text=True, bufsize=1, cwd=LEAN,
                                     start_new_session=True)   # own session: a terminal Ctrl-C reaches only the driver, which then lets the batches in flight finish

    def send(self, line):
        self.proc.stdin.write(line + "\n"); self.proc.stdin.flush()

    def recv(self):
        line = self.proc.stdout.readline()
        if not line: raise RuntimeError("worker died (see pinhole.log)")
        return line.rstrip("\n")

    def job(self, lo, hi):
        self.send(f"J {lo} {hi}")
        sp = []
        while True:
            l = self.recv()
            if l.startswith("S "): sp.append(l.split(" ", 6))
            elif l.startswith("R "):
                f = l.split(" ")
                if int(f[1]) != lo or int(f[2]) != hi: raise RuntimeError("worker answered another range")
                return sp, int(f[3]), int(f[4]), f[5:]
            else: raise RuntimeError("worker: " + l)

    def job_bytes(self, lo, hi):
        """-> (special lines, ms, simulated, bytes, histogram, check stats = None)"""
        sp, ms, nsim, toks = self.job(lo, hi)
        data, cnt = expand(toks, lo, hi)
        return sp, ms, nsim, data, cnt, None

    def close(self):
        try: self.send("Q"); self.proc.wait(5)
        except Exception: self.proc.kill()


class CWorker:
    """--engine c. The C engine computes the chunk; then umbrute (ground truth) re-runs
       - every NOTABLE result: byte >= 240 except 251 (loop in place) and 255 (pruned), i.e. dead >= 240 gt, flying,
         undecided, out of scope, and the C-only 254 (box/array overflow: the C build cannot decide it, Lean can);
       - a random fraction `frac` of all other indices (dead < 240 gt, loops in place, pruned).
       The byte stored is always umbrute's, and the `special` rows (tower info) come from umbrute only, so the database
       content equals a pure umbrute run on every rechecked index. A C/Lean difference is recorded in `cmismatch`.
       Not rechecked: the unsampled dead / loop / pruned bytes (trusted from C, validated statistically)."""
    def __init__(self, p, log, frac):
        self.cfg, self.frac, self.lean = cfg_args(p), frac, Worker(p, log)

    def job_bytes(self, lo, hi):
        import numpy as np
        t0 = time.time()
        r = subprocess.run([str(CBIN), *self.cfg, "J", str(lo), str(hi)], stdin=subprocess.DEVNULL, capture_output=True,
                           start_new_session=True)
        if r.returncode or len(r.stdout) != hi - lo: raise RuntimeError(f"C engine failed on {lo}..{hi}: {r.stderr[-200:]!r}")
        data = bytearray(r.stdout)
        a = np.frombuffer(r.stdout, np.uint8)
        forced = np.flatnonzero((a >= DEAD_LONG) & (a != LOOP) & (a != SKIP))
        rng = np.random.default_rng([lo, hi])
        k = int(rng.binomial(hi - lo, self.frac)) if self.frac > 0 else 0
        sampled = np.setdiff1d(rng.choice(hi - lo, size=k, replace=False), forced) if k else np.empty(0, np.int64)
        sp, bad = [], []
        for i in np.concatenate([forced, sampled]).tolist():
            lsp, _, _, toks = self.lean.job(lo + i, lo + i + 1)
            v = expand(toks, lo + i, lo + i + 1)[0][0]
            if v != data[i]: bad.append((lo + i, data[i], v))
            data[i] = v
            sp += lsp
        data = bytes(data)
        cnt = histogram(data)
        return sp, int(1000 * (time.time() - t0)), (hi - lo) - cnt.get(SKIP, 0), data, cnt, (len(forced), len(sampled), bad)

    def close(self):
        self.lean.close()


def make_worker(p, log, a):
    return CWorker(p, log, a.check_frac) if a.engine == "c" else Worker(p, log)


def expand(tokens, lo, hi):
    """RLE tokens -> (bytes, {value: count})."""
    buf, cnt = bytearray(), {}
    for t in tokens:
        if not t: continue
        v, _, n = t.partition("x")
        v, n = int(v, 16), int(n) if n else 1
        buf += bytes([v]) * n
        cnt[v] = cnt.get(v, 0) + n
    if len(buf) != hi - lo: raise RuntimeError("bad chunk length")
    return bytes(buf), cnt


# ---------------------------------------------------------------- one run
def execute_run(db, run, a, log):
    p = params(run, a)
    if p["series"] == "C" and a.engine == "c" and CBIN != CBIN_X: sys.exit("series C (runs 9-10) needs --engine umflat-cx (or umbrute): umflat-c does not know it")
    ensure_run(db, run, p)
    total = raw_total(p)
    todo = gaps(db, run, total)
    done0 = total - sum(h - l for l, h in todo)
    lock, stop, err = threading.Lock(), threading.Event(), []
    results = queue.Queue()

    def take(n):
        with lock:
            if not todo: return None
            lo, hi = todo[0]
            hi2 = min(hi, lo + n)
            if hi2 == hi: todo.pop(0)
            else: todo[0][0] = hi2
            return lo, hi2

    def loop(w):
        size = 512
        try:
            while not stop.is_set():
                j = take(size)
                if j is None: break
                sp, ms, nsim, data, cnt, chk = w.job_bytes(*j)
                results.put((j, sp, ms, nsim, zlib.compress(data, 6), cnt, chk))
                size = int(min(MAX_CHUNK, max(64, size * min(4.0, a.chunk_sec / max(ms / 1000, 0.01)))))
        except Exception as e:
            err.append(str(e)); stop.set()
        finally:
            results.put(None)

    print(f"\n=== Run {run}: series {p['series']}, blocks {[ALPHA[p['series']][i] for i in range(p['k'])]}, "
          f"new {[ALPHA[p['series']][i] for i in p['new']]}, height 1..{p['lmax']}")
    print(f"    raw index space {fmt_n(total)}" + (f", already done {100 * done0 / total:.1f}% (resuming)" if done0 else ""))
    workers = [make_worker(p, log, a) for _ in range(a.workers)]
    threads = [threading.Thread(target=loop, args=(w,), daemon=True) for w in workers]
    for t in threads: t.start()
    row = db.execute("SELECT done_raw, sim, busy_ms, hist FROM runs WHERE run=?", (run,)).fetchone()
    done, sim, busy, hist = row[0], row[1], row[2], {int(k): v for k, v in json.loads(row[3]).items()}
    t0, last_draw, alive = time.time(), 0.0, len(threads)
    s_done, s_sim, rate_hist = 0, 0, []
    interrupted = False
    db.execute("INSERT OR IGNORE INTO ccheck(run) VALUES(?)", (run,))

    def store(r):
        nonlocal done, sim, busy
        (lo, hi), sp, ms, nsim, blob, cnt, chk = r
        for k, v in cnt.items(): hist[k] = hist.get(k, 0) + v
        done += hi - lo; sim += nsim; busy += ms
        with db:
            db.execute("INSERT INTO chunks VALUES(?,?,?,?)", (run, lo, hi, blob))
            for s in sp:
                idx, code, gt, dig, info = int(s[1]), int(s[2]), int(s[3]), s[4], " ".join(s[5:])   # info = p= t0= v= zt= (was s[5]: only p=)
                db.execute("INSERT OR REPLACE INTO special VALUES(?,?,?,?,?,?)",
                           (run, idx, tower_name(p, [ord(c) - 48 for c in dig]), code, -1 if code == FLY else gt, info))   # umbrute prints digit d as chr(48 + d)
            if chk:
                db.execute("UPDATE ccheck SET forced=forced+?, sampled=sampled+?, mismatches=mismatches+? WHERE run=?",
                           (chk[0], chk[1], len(chk[2]), run))
                for idx, c, l in chk[2]:
                    db.execute("INSERT OR REPLACE INTO cmismatch VALUES(?,?,?,?)", (run, idx, c, l))
                    print(f"\n    CRITICAL: C/Lean mismatch run {run} idx {idx}: C {c}, umbrute {l} (umbrute's value stored)")
            db.execute("UPDATE runs SET done_raw=?, sim=?, busy_ms=?, hist=? WHERE run=?",
                       (done, sim, busy, json.dumps(hist), run))
        return hi - lo, nsim
    try:
        while alive:
            try: r = results.get(timeout=0.25)
            except queue.Empty: r = False
            if r is None: alive -= 1
            elif r:
                dn, ns = store(r)
                s_done += dn; s_sim += ns
            now = time.time()
            if now - last_draw >= 0.25:
                last_draw = now
                rate_hist.append((now, s_done)); rate_hist = [x for x in rate_hist if now - x[0] <= 15]
                rr = (s_done - rate_hist[0][1]) / max(now - rate_hist[0][0], 1e-9) if len(rate_hist) > 1 else 0
                draw(done, total, s_sim / max(now - t0, 1e-9), rr, (total - done) / rr if rr > 0 else None)
    except KeyboardInterrupt:
        interrupted = True
        stop.set()
        print("\n    Ctrl-C: finishing the chunks in flight (<~1 s) and saving ...")
        while alive:
            r = results.get()
            if r is None: alive -= 1; continue
            store(r)
    finally:
        for w in workers: w.close()
        with db:
            db.execute("UPDATE runs SET wall=wall+? WHERE run=?", (time.time() - t0, run))
    if err:
        sys.exit(f"\nERROR: {err[0]}")
    draw(done, total, 0, 0, 0); print()
    if interrupted:
        print(f"    paused at {100 * done / total:.1f}%. Start the program again to resume.")
        return False
    return True


def draw(done, total, att_s, raw_s, eta):
    w = 30
    f = done / total
    bar = "#" * int(w * f) + "-" * (w - int(w * f))
    sys.stdout.write(f"\r    [{bar}] {100 * f:5.1f}%  {fmt_n(done)}/{fmt_n(total)} idx  {fmt_n(att_s)} att/s  ETA {fmt_t(eta)}   ")
    sys.stdout.flush()


# ---------------------------------------------------------------- results
def report(db, run, nworkers=None):
    p = json.loads(db.execute("SELECT params FROM runs WHERE run=?", (run,)).fetchone()[0])
    done, tot, sim, busy, wall, hist = db.execute("SELECT done_raw, raw_total, sim, busy_ms, wall, hist FROM runs WHERE run=?", (run,)).fetchone()
    hist = {int(k): v for k, v in json.loads(hist).items()}
    dead = {k: v for k, v in hist.items() if k < DEAD_LONG}
    nd = sum(dead.values())
    print(f"--- Results of run {run} ---")
    fly = db.execute("SELECT tower, info FROM special WHERE run=? AND code=? ORDER BY idx", (run, FLY)).fetchall()
    print(f"  FLYING MACHINES FOUND: {len(fly)}" + ("   <<<<<<<<" if fly else ""))
    for t, i in fly[:20]: print(f"     P0 S1 | {t}   [{i}]")
    if len(fly) > 20: print(f"     ... {len(fly) - 20} more (table `special`, code 250)")
    print(f"  attempts simulated {fmt_n(sim)}  (pruned by optimizations 1+2: {fmt_n(done - sim)} of {fmt_n(done)} raw indices)")
    other = {c: hist.get(c, 0) for c in (DEAD_LONG, LOOP, TIMEOUT, OOS)}
    print("  outcome: " + f"dead {fmt_n(nd)}" + "".join(f", {SPECIAL_NAME[c]} {fmt_n(v)}" for c, v in other.items() if v))
    if nd:
        mean = sum(k * v for k, v in dead.items()) / nd
        cum, marks, out = 0, [1, 2, 5, 10, 20, 50, 100], []
        for m in marks: out.append(f"<={m}gt {100 * sum(v for k, v in dead.items() if k <= m) / nd:.1f}%")
        print(f"  dead after: mean {mean:.1f} gt, max {max(dead)} gt; cumulative " + ", ".join(out))
    if sim and busy:
        print(f"  speed: {sim / (busy / 1000):,.0f} attempts/s per worker while busy, {sim / max(wall, 1e-9):,.0f} att/s overall wall "
              f"({fmt_t(wall)} of wall time over all sessions)" + (f"; workers busy {100 * busy / 1000 / max(wall * nworkers, 1e-9):.0f}% of the wall time" if nworkers else ""))
    chk = db.execute("SELECT forced, sampled, mismatches FROM ccheck WHERE run=?", (run,)).fetchone()
    if chk and (chk[0] or chk[1]):
        print(f"  C engine checks (umbrute = ground truth): {chk[0]:,} notable results re-run, {chk[1]:,} random others re-run, "
              f"MISMATCHES {chk[2]}" + ("   <<<<<<<< CRITICAL, see table cmismatch" if chk[2] else ""))
    print(f"  stored in the database: table chunks (1 byte per raw index), table special (notable towers)")


def estimate(db, run, a, log):
    """measure the run with ALL workers at once for --est-sec (default 6 s) on random unpruned attempts, so SMT/memory
    contention is included: -> (attempts left, seconds left, us per attempt per worker, pruning pass fraction, raw left, raw total)."""
    p = params(run, a)
    total = raw_total(p)
    left = sum(h - l for l, h in gaps(db, run, total))
    ws = [Worker(p, log) for _ in range(a.workers if a.engine == "lean" else 1)]
    out, errs = [], []

    def go(w, i):
        try:
            w.send(f"E {i + 1} 300000"); e = w.recv().split(); n, pas, ns = int(e[1]), int(e[2]), int(e[3])
            t0, done, ms = time.time(), 0, 0
            while time.time() - t0 < (a.est_sec if a.engine == "lean" else 0.5):
                w.send(f"B {i * 1000 + done + 7} 200"); b = w.recv().split(); done += int(b[1]); ms += int(b[2])
            out.append((n, pas, ns, done, ms))
        except Exception as e:
            errs.append(str(e))
    try:
        th = [threading.Thread(target=go, args=(w, i)) for i, w in enumerate(ws)]
        for t in th: t.start()
        for t in th: t.join()
    finally:
        for w in ws: w.close()
    if errs or not out: sys.exit("estimate failed: " + (errs[0] if errs else "no data"))
    frac = sum(o[1] for o in out) / sum(o[0] for o in out)
    ns = sum(o[2] for o in out) / len(out)
    per = sum(o[4] for o in out) / 1000 / max(sum(o[3] for o in out), 1)   # busy seconds per attempt per worker, all workers running
    if a.engine == "c":   # C attempt time, all workers at once (the umbrute rechecks are not included)
        ps = [subprocess.Popen([str(CBIN), *cfg_args(p), "B", str(i + 1), "20000"], stdout=subprocess.DEVNULL,
                               stderr=subprocess.PIPE, text=True, start_new_session=True) for i in range(a.workers)]
        tm = [float(q.communicate()[1].split(" gt, ")[1].split(" s")[0]) for q in ps]
        per = sum(tm) / len(tm) / 20000
    att = left * frac
    sec = (att * per + left * ns * 1e-9) / a.workers
    return att, sec, per, frac, left, total


def ask(db, nxt, a, log):
    att, sec, per, frac, left, total = estimate(db, nxt, a, log)
    p = params(nxt, a)
    print(f"\nNext: run {nxt} (series {p['series']}, blocks {[ALPHA[p['series']][i] for i in range(p['k'])]}, new {[ALPHA[p['series']][i] for i in p['new']]})")
    print(f"  raw index space {fmt_n(total)}" + (f", {fmt_n(left)} left" if left < total else "") + f"; ~{100 * frac:.2g}% survive the pruning")
    print(f"  estimate: ~{fmt_n(att)} attempts, ~{fmt_t(sec)} on {a.workers} workers "
          f"(measured with all {a.workers} workers for {a.est_sec:.0f} s: {per * 1e6:.0f} us/attempt/worker)")
    if a.yes: print(f"  -y: starting run {nxt} without asking"); return True
    try: ans = input(f"  Start run {nxt}? [y = start / n = cancel] ").strip().lower()
    except EOFError: ans = "n"
    return ans in ("y", "yes")


def choose_next(db, cur, a, log):
    n = cur + 1
    while n <= 8:
        if complete(db, n):
            print(f"\n(run {n} is already complete in the database, skipping)"); n += 1; continue
        if ask(db, n, a, log): return n
        if n <= 4: print("  cancelled: jumping to run 5"); n = 5
        else: return None
    return None


# ---------------------------------------------------------------- lookup / status
def lookup(db, a):
    run, spec = int(a.lookup[0]), a.lookup[1]
    p = params(run, a)
    ensure_run(db, run, p)
    idx = int(spec) if spec.isdigit() else encode(p, [ALPHA[p["series"]].index(x) for x in spec.split(".")])
    d = decode(p, idx)
    row = db.execute("SELECT lo, hi, data FROM chunks WHERE run=? AND lo<=? ORDER BY lo DESC LIMIT 1", (run, idx)).fetchone()
    print(f"run {run} index {idx} tower (bottom first) {tower_name(p, d)}")
    if not row or row[1] <= idx: print("  not computed yet"); return
    v = (zlib.decompress(zlib.decompress(row[2][4:])) if bytes(row[2][:4]) == b"UMZ2" else zlib.decompress(row[2]))[idx - row[0]]
    sp = db.execute("SELECT gt, info FROM special WHERE run=? AND idx=?", (run, idx)).fetchone()
    print("  " + ("pruned (not simulated)" if v == SKIP else f"dead after {v} gt" if v < DEAD_LONG else
          f"{SPECIAL_NAME[v]}  gt={sp[0] if sp else '?'}  {sp[1] if sp else ''}"))


def status(db, a):
    for r in sorted(RUNS):
        s = run_state(db, r)
        print(f"run {r}: " + ("not started" if not s else f"{100 * s[0] / s[1]:.1f}% of {fmt_n(s[1])} raw indices"))
        if s and s[0]: report(db, r)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--db", default=str(HERE / "pinhole.sqlite3"))
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--tmax", type=int, default=400, help="gt before an attempt counts as undecided")
    ap.add_argument("--y0", type=int, default=64, help="world y of P0 (matters for the HashMap order of the model, ASSUMPTIONS L1)")
    ap.add_argument("--lmax-b", type=int, default=12, help="max tower height in runs 5-8 (runs 1-4: 11, the push limit)")
    ap.add_argument("--chunk-sec", type=float, default=0.5, help="target duration of one batch = max work lost by a crash")
    ap.add_argument("--no-s1-prune", action="store_true", help="series A: also simulate towers where S1 can never be powered (they cannot fly)")
    ap.add_argument("--est-sec", type=float, default=6.0, help="seconds all workers spend measuring the next run for the estimate")
    ap.add_argument("--start-run", type=int, help="first run (default: first incomplete)")
    ap.add_argument("--engine", choices=["lean", "c", "umbrute", "umflat-c", "umflat-cx"], default="lean",
                    help="lean: umbrute only. c: C engine + umbrute re-runs of all notable results and of --check-frac of the rest")
    ap.add_argument("--check-frac", type=float, default=1e-4,
                    help="--engine c: fraction of the non-notable results (dead, loop in place, pruned) re-run on umbrute")
    ap.add_argument("--only-run", type=int, help="run only this run, then exit")
    ap.add_argument("-y", "--yes", action="store_true", help="accept every run without asking (the estimate is still printed)")
    ap.add_argument("--status", action="store_true", help="print the state of the database and exit")
    ap.add_argument("--lookup", nargs=2, metavar=("RUN", "INDEX|od.ou.gl"), help="look up one tower in the database")
    a = ap.parse_args()
    if a.engine == "umflat-cx": globals()["CBIN"] = CBIN_X
    a.engine = {"umbrute": "lean", "umflat-c": "c", "umflat-cx": "c"}.get(a.engine, a.engine)   # BF problems registry names (problems.ENGINES)
    if a.engine == "c" and not CBIN.exists(): sys.exit(f"{CBIN} missing: cd {CBIN.parent} && ./build.sh")
    if not BIN.exists(): sys.exit(f"{BIN} missing: cd {LEAN} && systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 lake build umbrute")
    db = open_db(a.db)
    if a.status: return status(db, a)
    _lock = writer_lock(a.db)
    if a.lookup: return lookup(db, a)
    log = open(HERE / "pinhole.log", "ab")
    cur = a.only_run or a.start_run or next((r for r in sorted(RUNS) if not complete(db, r)), None)
    if cur is None:
        print("All runs are complete."); return status(db, a)
    print(f"database {a.db}, {a.workers} workers, tmax {a.tmax} gt, y0 {a.y0}, engine {a.engine}"
          + (f" (umbrute re-runs all notable results + {a.check_frac:g} of the rest)" if a.engine == "c" else ""))
    while cur:
        if not execute_run(db, cur, a, log): return
        report(db, cur, a.workers)
        cur = None if a.only_run else choose_next(db, cur, a, log)
    print("\nDone / exiting. `--status` shows everything in the database.")


if __name__ == "__main__":
    main()
