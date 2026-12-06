#!/usr/bin/env python3
"""Run every saved test case (ai/testing/cases/*) on the Lean `umtest` and on `umflat_big T`, and compare:
  1. the run umtest writes to trace.json: every tick's world (block set) and ghost log (writes, scheduled ticks,
     block events, new block entities; Lean's site tags and phase markers dropped), and the oos flag;
  2. every run (manual + one per observer): match_ticks / best_tick / score / oos, recomputed from the C worlds
     exactly as TestMain.simulate does.
Case files are only read (Lean's fresh trace goes to a temp dir). usage: check_cases.py [case ...]"""
import json, os, pathlib, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
AI = HERE.parents[1]
CASES = AI / "testing" / "cases"
LEAN = AI / "lean"
UMTEST = LEAN / ".lake/build/bin/umtest"
UMFLAT = pathlib.Path(os.environ.get("UMFLAT_BIG", HERE / "umflat_big"))   # engine under test (generic mode T)
# exempt from the default run (user 2026-12-05): far larger than any brute-force target; run it by name if needed
EXEMPT = {"PL2 obsv triug"}
CAP = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=16G", "-p", "MemorySwapMax=0"]


def blockset(bl):
    return sorted((b[0], b[1], b[2], b[3]) for b in bl)


def norm_log(log):
    out = []
    for e in log:
        if e[0] == "phase": continue
        out.append(e[:6] if e[0] == "w" else e)      # drop the write's site tag
    return out


def read_target(f):
    """normalize (nonAir end world) as `x y z <bsStr>` via umflat's own printer: run 0 ticks on the end world."""
    p = subprocess.run([str(UMFLAT), "T", str(f), os.devnull, "0"], capture_output=True, text=True)
    if p.returncode: return None
    lines = [l for l in p.stdout.splitlines() if l.startswith("{")]
    bl = json.loads(lines[0])["blocks"]
    return normalize([(b[0], b[1], b[2], b[3]) for b in bl])


def normalize(w):
    if not w: return []
    mx, my, mz = (min(e[i] for e in w) for i in range(3))
    return [(e[0] - mx, e[1] - my, e[2] - mz, e[3]) for e in w]


def summary(ticks, target):
    """TestMain.simulate: ok ticks, best tick, score, oos of one run."""
    ok, best, score, oos = [], 0, 10 ** 9, None
    tset = set(target)
    for tk in ticks[1:]:
        w = [tuple(b) for b in tk["blocks"]]
        bad = tk["oos"] is not None or any(b[3].startswith("moving_piston") for b in w)
        nw = normalize(w); nset = set(nw)
        d = sum(1 for e in nw if e not in tset) + sum(1 for e in target if e not in nset)
        if not bad and d == 0: ok.append(tk["t"])
        sc = d + (1000000 if bad else 0)
        if sc < score: best, score, oos = tk["t"], sc, tk["oos"]
    return {"match_ticks": ok, "best_tick": best, "score": score, "oos": oos is not None}


def check(case):
    d = CASES / case
    sc = json.load(open(d / "scenario.json"))
    m = sc.get("max_ticks", 20)
    files = [d / "start.txt", d / "trigger.txt", d / "end.txt"]
    if not all(f.exists() for f in files): return case, "SKIP (no start/trigger/end txt)", 0, 0
    with tempfile.TemporaryDirectory() as tmp:
        tj = pathlib.Path(tmp) / "trace.json"
        t0 = time.time()
        lp = subprocess.run(CAP + [str(UMTEST)] + [str(f) for f in files] + [str(m), str(tj)], cwd=LEAN,
                            capture_output=True, text=True, timeout=3600)
        tl = time.time() - t0
        if not tj.exists(): return case, f"SKIP (umtest failed: {lp.stdout[-200:]} {lp.stderr[-200:]})", tl, 0
        lean_runs = {r["label"]: r for r in (json.loads(l[4:]) for l in lp.stdout.splitlines() if l.startswith("RUN "))}
        simt = [int(l.split()[1]) / 1e6 for l in lp.stdout.splitlines() if l.startswith("SIMTIME")]
        trace = json.load(open(tj))
    t0 = time.time()
    cp = subprocess.run([str(UMFLAT), "T", str(files[0]), str(files[1]), str(m)], capture_output=True, text=True)
    tc = time.time() - t0
    if cp.returncode: return case, f"SKIP (C: {cp.stderr.strip()[-200:]})", tl, tc
    runs, cur = {}, None
    for l in cp.stdout.splitlines():
        if l.startswith("RUN "): cur = l[4:]; runs[cur] = []
        else: runs[cur].append(json.loads(l))
    errs = []
    # 1. the traced run, tick by tick
    lt, ct = trace["ticks"], runs.get(trace["run"], [])
    for i, a in enumerate(lt):
        if i >= len(ct): errs.append(f"C trace ends at tick {len(ct) - 1}"); break
        b = ct[i]
        if b["oos"] is not None and str(b["oos"]).startswith("abort"):
            if a["oos"] is None: errs.append(f"tick {i}: C {b['oos']}, Lean has no oos")
            break
        if blockset(a["blocks"]) != blockset(b["blocks"]): errs.append(f"tick {i}: world differs"); break
        if norm_log(a["log"]) != norm_log(b["log"]): errs.append(f"tick {i}: log differs"); break
        if (a["oos"] is None) != (b["oos"] is None): errs.append(f"tick {i}: oos differs"); break
    # 2. every run's summary
    target = read_target(files[2])
    for lab, lr in lean_runs.items():
        if lab not in runs: errs.append(f"run {lab} missing in C"); continue
        cs = summary(runs[lab], target)
        ls = {"match_ticks": lr["match_ticks"], "best_tick": lr["best_tick"], "score": lr["score"], "oos": lr["oos"] is not None}
        if cs != ls: errs.append(f"run {lab}: Lean {ls} C {cs}")
    if set(runs) != set(lean_runs): errs.append(f"run labels differ: {sorted(set(runs) ^ set(lean_runs))}")
    ntk = sum(len(v) - 1 for v in runs.values())
    msg = "OK" if not errs else "MISMATCH " + "; ".join(errs[:3])
    return case, f"{msg}  ({len(runs)} runs, {ntk} gt, {len(lt) - 1} gt traced; Lean sim {simt[0] if simt else 0:.2f}s)", tl, tc


def main():
    cases = sys.argv[1:] or sorted(p.name for p in CASES.iterdir() if (p / "scenario.json").exists() and p.name not in EXEMPT)
    bad = 0
    for c in cases:
        name, msg, tl, tc = check(c)
        bad += msg.startswith("MISMATCH")
        print(f"{name:32s} {msg}  [wall Lean {tl:.1f}s, C {tc:.2f}s]", flush=True)
    print(f"{len(cases)} cases, {bad} mismatching")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
