#!/usr/bin/env python3
"""PROTOTYPE protocol worker with real Lean simulation: one `umtest` process per state (slow: process start + full trace JSON).
Outcome from the trace with the test bench's period finder (tools/speed.py, as run_case.py's verdicts):
  oos reported by umtest -> oos; exact period with displacement -> flying (p, t0, v); period 1 (world stops changing) -> dead (gt = first
  unchanging tick); other period -> loop; no period within tmax -> undecided.
Limits (prototype): 'dead' = the blocks stop changing (pending scheduled ticks after that are not seen); zt is not reported (0)."""
import atexit, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); TESTING = os.path.dirname(HERE)
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(TESTING, "tools"))
import workerlib, decode, speed

LEAN = os.path.join(os.path.dirname(TESTING), "lean"); UMTEST = os.path.join(LEAN, ".lake", "build", "bin", "umtest")
TMP = tempfile.mkdtemp(prefix="bfw_umtest_"); atexit.register(shutil.rmtree, TMP, True)


def run(cfg, codes, ticks, extra=None):
    """extra (range mode re-checks, geometry shapes): {"blocks": [[x,y,z,name,props]] world coords, "trigger_line": str} replaces slots + trigger."""
    tl = extra.get("trigger_line") or "" if extra else cfg.get("trigger_line")   # extra without trigger_line: no trigger at all (state without piston)
    if tl is None: raise ValueError("this trigger cannot be expressed for umtest")
    blocks = [tuple(b) for b in extra["blocks"]] if extra else workerlib.state(cfg, codes)
    w = lambda f, t: open(os.path.join(TMP, f), "w").write(t)
    w("start.txt", "\n".join(decode.line(*b) for b in blocks) + "\n"); w("trigger.txt", (tl + "\n" if tl else "") + "noauto\n"); w("end.txt", "")
    tr = os.path.join(TMP, "trace.json")
    if os.path.exists(tr): os.remove(tr)
    p = subprocess.run([UMTEST] + [os.path.join(TMP, f) for f in ("start.txt", "trigger.txt", "end.txt")] + [str(ticks), tr], cwd=LEAN, capture_output=True, text=True, timeout=600)
    runs = [json.loads(l[4:]) for l in p.stdout.splitlines() if l.startswith("RUN ")]
    oos = next((r["oos"] for r in runs if r.get("oos")), None)
    if not os.path.exists(tr): raise RuntimeError("umtest wrote no trace: " + (p.stderr or p.stdout)[-300:])
    return json.load(open(tr)), oos


def simulate(cfg, items):
    out = []
    for idx, codes, *extra in items:
        try:
            t, oos = run(cfg, codes, cfg["tmax"], extra[0] if extra else None)
        except decode.Unsupported as e:
            out.append([idx, "oos", -1, f"unsupported: {e}"]); continue
        if oos: out.append([idx, "oos", -1, str(oos)[:200]]); continue
        sp = speed.speed(t)
        if "period" not in sp: out.append([idx, "undecided", cfg["tmax"], ""])
        elif any(sp["pdisp"]): out.append([idx, "flying", -1, "p=%d t0=%d v=%s zt=0" % (sp["period"], sp["start"], ",".join(map(str, sp["pdisp"])))])
        elif sp["period"] == 1: out.append([idx, "dead", sp["start"], ""])
        else: out.append([idx, "loop", sp["start"], "p=%d" % sp["period"]])
    return out


def trace(cfg, idx, codes, ticks):
    return run(cfg, codes, ticks)[0]


if __name__ == "__main__":
    workerlib.serve("lean-generic/umtest", "proto-0.1", simulate, trace)
