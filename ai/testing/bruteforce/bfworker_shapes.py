#!/usr/bin/env python3
"""Range worker (WORKER_PROTOCOL.md, range mode) for geometry `shapes`: the C shapes driver ai/flat/c/umshapes decodes and simulates
whole index ranges (engine = locked C transcription, ai/flat/c/engine/). The placement table is shapes.py's (same file the C reads).
hello: {"ranges": true}; {"op": "range", "lo", "hi"} -> {"op": "done", "ms", "nsim", "data": base64 of one outcome byte per index}.
Bytes: 0..239 dead (gt), 240 dead >= 240, 249 out of the world box, 250 flying, 251 loop in place, 252 undecided, 253 out of scope,
254 C capacity overflow. The driver (bfdriver.py) re-runs the notable ones on Lean."""
import base64, hashlib, json, os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import shapes, workerlib

C = os.path.join(HERE, "..", "..", "flat", "c")          # default: the locked engine (umshapes-c)
BIN = os.path.join(C, "umshapes")
ENGINE = "umshapes-c"


def use_model(model):
    """--model MC26.3/Core_entities: run that ai/engines model's umshapes instead (engine umshapes-ent-c)"""
    global C, BIN, ENGINE
    C = os.path.join(HERE, "..", "..", "engines", *model.split("/"), "c"); BIN = os.path.join(C, "umshapes"); ENGINE = "umshapes-ent-c"


def version():
    h = hashlib.sha256()
    for f in sorted(os.listdir(os.path.join(C, "engine"))): h.update(open(os.path.join(C, "engine", f), "rb").read())
    h.update(open(os.path.join(C, "drv_shapes.c"), "rb").read())
    return h.hexdigest()[:12]


def main():
    import argparse
    ap = argparse.ArgumentParser(); ap.add_argument("--config", required=True); ap.add_argument("--model")
    a = ap.parse_args(); cfg = json.load(open(a.config))
    if a.model: use_model(a.model)
    g = cfg["geometry"]; w = cfg["world"]
    tab = shapes.table_of({"geometry": g, "world": w, "budget": cfg["budget"], "blocks": cfg["blocks"], "prune": cfg.get("prune", [])})
    o = cfg["origin"]; at = w.get("at", [-8, -8, -8]); wo = [o[i] + at[i] for i in range(3)]
    args = [BIN, tab.path, str(cfg["tmax"]), *map(str, wo), *map(str, w["size"])]
    out = sys.stdout
    def send(d): out.write(json.dumps(d) + "\n"); out.flush()
    send({"op": "hello", "protocol": workerlib.PROTOCOL, "engine": ENGINE, "version": version(), "ranges": True})
    for line in sys.stdin:
        if not line.strip(): continue
        try:
            m = json.loads(line); op = m.get("op")
            if op == "quit": break
            if op != "range": send({"op": "error", "msg": f"op {op} not supported (range worker)"}); continue
            t = time.process_time(); t0 = time.time()
            p = subprocess.run(args + ["J", str(m["lo"]), str(m["hi"])], capture_output=True)
            if p.returncode: send({"op": "error", "msg": p.stderr.decode()[-300:]}); continue
            send({"op": "done", "ms": int(1000 * (time.time() - t0)), "nsim": len(p.stdout) - p.stdout.count(255), "data": base64.b64encode(p.stdout).decode()})
        except Exception as e:
            send({"op": "error", "msg": f"{type(e).__name__}: {e}"})


if __name__ == "__main__":
    main()
