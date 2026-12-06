# Brute-force worker protocol `um-bf-worker/1`

How the generic driver (`bfdriver.py`) talks to a simulator worker. Language-neutral: a worker is any program that reads JSON
lines on stdin and writes JSON lines on stdout. stderr is free for logs (the driver appends it to `bfdriver.log`).
Reference workers: `bfworker_mock.py` (fake outcomes) and `bfworker_umtest.py` (real Lean simulation via `umtest`, slow);
Python helper: `workerlib.py`.

## Start
`<model.command or the engine's default command> --config FILE`

`FILE` is JSON (`problems.worker_config`), already resolved, so a worker needs no TOML or inheritance logic:
| key | meaning |
|---|---|
| `protocol` | `"um-bf-worker/1"` |
| `problem`, `run`, `run_hash` | identity of the run |
| `alphabet` | codes in digit order |
| `blocks` | code -> block state (`"observer[facing=up]"`, `"air"` = empty) |
| `slots` | `[[x,y,z], ...]` relative to `origin`; state code i goes to `slots[i]` |
| `constant` | `[{"at": [x,y,z], "block": state}, ...]` relative to `origin` |
| `origin` | world position of (0,0,0) |
| `placement` | `"silent"` = place blocks as listed, no updates |
| `trigger` | `{"kind": "pulse"/"fire"/"update"/"poke", "at": [x,y,z], "block": ..., "removed_after_tick": n}` (relative) |
| `trigger_line` | the same as an `umtest` trigger.txt line in world coords, or null if umtest cannot express it |
| `win`, `tmax` | winning condition table; max game ticks per state |
| `records` | statistics the run wants (`gt`, `period`, `t0`, `velocity`, `zt`, `runtime`, `trace`) |
| `codes`, `model` | outcome codes of the db; the model table (engine, version, command) |

## Messages
The worker first writes its hello. After that it answers each request, in order, with exactly one line.

| direction | message |
|---|---|
| worker -> driver (first line) | `{"op": "hello", "protocol": "um-bf-worker/1", "engine": "name", "version": "x"}` |
| driver -> worker | `{"op": "sim", "items": [[idx, ["ou","pu",...]], ...]}`: states to simulate (codes, first slot first; already filtered by the driver) |
| worker -> driver | `{"op": "done", "ms": cpu_ms, "results": [[idx, outcome, gt, info], ...]}`: one result per item, any order |
| driver -> worker | `{"op": "trace", "idx": i, "codes": [...], "ticks": n}`: full trace of one state |
| worker -> driver | `{"op": "trace", "idx": i, "trace": <JSON: the umtest trace.json format, or any JSON>}` |
| driver -> worker | `{"op": "quit"}` (the worker exits; EOF on stdin means the same) |
| worker -> driver (any time instead of an answer) | `{"op": "error", "msg": "..."}`: the driver stops the run (results so far are kept) |

A worker that answers nothing for `--worker-timeout` seconds (default 600; size of a batch: about `--chunk-sec`) is killed and the run stops.
`model.command` is split with shell quoting (`shlex`).

`outcome` is one of `dead` (gt = ticks until steady dead), `flying` (info `p=<period> t0=<start> v=dx,dy,dz zt=<0-ticks>`),
`loop` (repeats in place; gt = start of the loop or -1), `undecided` (still changing at tmax), `oos` (out of the model's scope; info = reason).

## What the driver does (not the worker)
- Enumeration, encoding, `new` filter, trailing air, prunes (`prunes.py`), batching (adaptive size, `--chunk-sec`), parallel workers.
- Byte per raw index in table `chunks` (`dead` gt < 240 -> gt, >= 240 -> 240 + `special` row, flying 250, loop 251, undecided 252, oos 253,
  pruned 255), notable rows in `special`, win condition (`dead` with min_gt, `custom` hook) -> code `win` (254) rows, traces (record `trace`)
  in table `traces`, run identity (`runs.params`: run_hash, engine, version, resolved config), resume, progress line, estimates, prompts.

## Range mode (native workers, e.g. bfworker_shapes.py / umshapes-c)
A worker whose hello has `"ranges": true` decodes the indices itself:
| direction | message |
|---|---|
| driver -> worker | `{"op": "range", "lo": a, "hi": b}` |
| worker -> driver | `{"op": "done", "ms": wall_ms, "nsim": n, "data": base64 of one outcome byte per index a..b-1}` |
The driver re-runs notable bytes (>= dead_long except loop / pruned / out_of_world) and a `--check-frac` sample on the Lean worker
(`lean-generic`): `sim` items then carry a third element `{"blocks": [[x,y,z,name,props], ...] world coords, "trigger_line": "update x y z" or null}`
that replaces the slots and the run's trigger.
