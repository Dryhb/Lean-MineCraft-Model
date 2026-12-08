"""Helper for Python protocol workers (WORKER_PROTOCOL.md): argument parsing, hello, message loop, state building.
A worker module calls serve(engine, version, simulate, trace=None):
  simulate(cfg, items) -> [[idx, outcome, gt, info], ...]   (items = [[idx, codes], ...])
  trace(cfg, idx, codes, ticks) -> JSON-able trace"""
import argparse, json, re, sys, time

PROTOCOL = "um-bf-worker/1"


def parse_block(s):
    m = re.fullmatch(r"\s*([a-z0-9_:]+)\s*(?:\[(.*)\])?\s*", s)
    props = dict(kv.split("=", 1) for kv in m.group(2).split(",")) if m.group(2) else {}
    return m.group(1), {k.strip(): v.strip() for k, v in props.items()}


def state(cfg, codes):
    """[(x, y, z, name, props)] in WORLD coords: constant blocks + the state's blocks in their slots (air omitted)."""
    o = cfg["origin"]; out = []
    for b in cfg["constant"]: out.append((b["at"][0] + o[0], b["at"][1] + o[1], b["at"][2] + o[2], *parse_block(b["block"])))
    for (x, y, z), c in zip(cfg["slots"], codes): out.append((x + o[0], y + o[1], z + o[2], *parse_block(cfg["blocks"][c])))
    return [b for b in out if b[3] != "air"]


def serve(engine, version, simulate, trace=None):
    ap = argparse.ArgumentParser(); ap.add_argument("--config", required=True); a = ap.parse_args()
    cfg = json.load(open(a.config))
    if cfg.get("protocol") != PROTOCOL: sys.exit(f"protocol {cfg.get('protocol')} not supported")
    out = sys.stdout
    def send(d): out.write(json.dumps(d) + "\n"); out.flush()
    send({"op": "hello", "protocol": PROTOCOL, "engine": engine, "version": version})
    for line in sys.stdin:
        if not line.strip(): continue
        try:
            m = json.loads(line); op = m.get("op")
            if op == "quit": break
            if op == "sim":
                t = time.process_time(); r = simulate(cfg, m["items"])
                send({"op": "done", "ms": int(1000 * (time.process_time() - t)), "results": r})
            elif op == "trace":
                if not trace: send({"op": "error", "msg": "this worker has no traces"}); continue
                send({"op": "trace", "idx": m["idx"], "trace": trace(cfg, m["idx"], m["codes"], m.get("ticks", cfg["tmax"]))})
            else: send({"op": "error", "msg": f"unknown op {op}"})
        except Exception as e:
            send({"op": "error", "msg": f"{type(e).__name__}: {e}"})
