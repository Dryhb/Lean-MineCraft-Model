#!/usr/bin/env python3
"""Range worker (WORKER_PROTOCOL.md, range mode) for geometry `cube` (copy of bfworker_shapes.py): the C driver ai/flat/c/umcube
(drv_cube.c) decodes, prunes (native) and simulates whole index ranges (engine = locked C transcription, ai/flat/c/engine/).
The spec file (the packed block of each code) is cube.py's.
hello: {"ranges": true}; {"op": "range", "lo", "hi"} -> {"op": "done", "ms", "nsim", "data": base64 of one outcome byte per index}.
Bytes: 255 pruned (native prunes), 0..239 dead (gt), 240 dead >= 240, 249 out of the world box, 250 flying, 251 loop in place, 252 undecided, 253 out of scope,
254 C capacity overflow. The driver (bfdriver.py) re-runs the notable ones on Lean."""
import base64, hashlib, json, os, subprocess, sys, time, zlib
import numpy as np
DL, LOOP, OOW, PR = 240, 251, 249, 255   # dead_long, loop_in_place, out_of_world, pruned (results.codes)
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import chunkz, cube, workerlib

C = os.path.join(HERE, "..", "..", "flat", "c")          # the locked engine (engine umcube-c)
VARIANTS = {"": ("umcube", "umcube-c", "engine", "drv_cube.c"),   # variant -> (binary, engine name, engine dir, driver source)
            "memo": ("umcube_memo", "umcube-memo-c", "engine_memo", "drv_cube_memo.c")}
BIN = os.path.join(C, "umcube"); ENGINE = "umcube-c"; EDIR, DRV = "engine", "drv_cube.c"


def version():
    h = hashlib.sha256()
    for f in sorted(os.listdir(os.path.join(C, EDIR))): h.update(open(os.path.join(C, EDIR, f), "rb").read())
    h.update(open(os.path.join(C, DRV), "rb").read())
    return h.hexdigest()[:12]


def main():
    import argparse
    global BIN, ENGINE, EDIR, DRV
    ap = argparse.ArgumentParser(); ap.add_argument("--config", required=True); ap.add_argument("--variant", default="", choices=sorted(VARIANTS))
    a = ap.parse_args(); cfg = json.load(open(a.config))
    b, ENGINE, EDIR, DRV = VARIANTS[a.variant]; BIN = os.path.join(C, b)
    g = cfg["geometry"]; w = cfg["world"]
    tab = cube.table_of({"geometry": g, "world": w, "alphabet": cfg["alphabet"], "blocks": cfg["blocks"], "prune": cfg.get("prune", [])})
    o = cfg["origin"]; at = w.get("at", [-8, -8, -8]); wo = [o[i] + at[i] for i in range(3)]
    args = [BIN, tab.spec(), str(cfg["tmax"]), *map(str, wo), *map(str, w["size"]), str(tab.size), str(tab.n)]
    out = sys.stdout
    def send(d): out.write(json.dumps(d) + "\n"); out.flush()
    send({"op": "hello", "protocol": workerlib.PROTOCOL, "engine": ENGINE, "version": version(), "ranges": True, "max_range": 1 << 32})   # sparse replies, sparse readers (chunkz.sparse): no dense array anywhere; offsets are uint32 (< 2^32)
    for line in sys.stdin:
        if not line.strip(): continue
        try:
            m = json.loads(line); op = m.get("op")
            if op == "quit": break
            if op != "range": send({"op": "error", "msg": f"op {op} not supported (range worker)"}); continue
            t = time.process_time(); t0 = time.time()
            p = subprocess.run(args + ["Q", str(m["lo"]), str(m["hi"])], capture_output=True)
            if p.returncode: send({"op": "error", "msg": p.stderr.decode()[-300:]}); continue
            n = m["hi"] - m["lo"]; k = int(np.frombuffer(p.stdout, np.uint32, 1)[0])
            nz = np.frombuffer(p.stdout, np.uint32, k, 4).astype(np.int64); v = np.frombuffer(p.stdout, np.uint8, k, 4 + 4 * k)   # sparse: all other indices are PR
            bc = np.bincount(v, minlength=256); bc[PR] += n - k
            # everything the driver needs, selected here (own process, in parallel): its Python thread does no per-index work
            forced = nz[(v >= DL) & (v != LOOP) & (v != OOW)]
            frac = float(m.get("frac", 0)); cand = []
            if frac > 0 and k:
                rng = np.random.default_rng([m["lo"], m["hi"]]); kk = int(rng.binomial(n, frac))
                if kk:
                    pick = np.setdiff1d(rng.choice(n, size=min(kk, n), replace=False), forced); pos = np.searchsorted(nz, pick).clip(0, k - 1)
                    hit = nz[pos] == pick; pick = pick[hit]; cand = pick[(v[pos[hit]] != PR) & (v[pos[hit]] != OOW)]
            vf = dict(zip(nz.tolist(), v.tolist()))
            done = {"op": "done", "ms": int(1000 * (time.time() - t0)), "nsim": k, "z": base64.b64encode(chunkz.pack_sparse(n, nz, v)).decode(),
                    "hist": {int(x): int(bc[x]) for x in np.flatnonzero(bc)}, "forced": [[int(i), vf[int(i)]] for i in forced],
                    "cand": [[int(i), vf[int(i)]] for i in cand], "oow": [int(i) for i in nz[v == OOW]]}
            send(done)
        except Exception as e:
            send({"op": "error", "msg": f"{type(e).__name__}: {e}"})


if __name__ == "__main__":
    main()
