#!/usr/bin/env python3
"""MOCK protocol worker: fake, deterministic outcomes (a hash of the state), no simulation. Tests formats, calls, the database and the tabs.
Outcome mix (by hash): ~60% dead (gt 1..60, some >= 240), ~30% loop, ~5% undecided, ~1% oos, ~0.3% 'flying'. NEVER a real result."""
import hashlib, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import workerlib


def h(codes, salt=""):
    return int.from_bytes(hashlib.blake2b((salt + ".".join(codes)).encode(), digest_size=8).digest(), "big")


def simulate(cfg, items):
    out = []
    for idx, codes in items:
        x = h(codes) % 10000
        if x < 30: out.append([idx, "flying", -1, f"p={2 + h(codes, 'p') % 20} t0={h(codes, 't') % 10} v=0,1,0 zt=0 mock"])
        elif x < 130: out.append([idx, "oos", -1, "mock oos"])
        elif x < 630: out.append([idx, "undecided", cfg["tmax"], "mock"])
        elif x < 3630: out.append([idx, "loop", -1, "p=2 mock"])
        elif x < 3700: out.append([idx, "dead", 240 + h(codes, 'g') % 200, "mock"])
        else: out.append([idx, "dead", 1 + h(codes, 'g') % 60, ""])
    return out


def trace(cfg, idx, codes, ticks):
    return {"mock": True, "idx": idx, "codes": codes, "state": [list(b[:3]) + [b[3], b[4]] for b in workerlib.state(cfg, codes)], "ticks": ticks}


if __name__ == "__main__":
    workerlib.serve("mock", "0.1", simulate, trace)
