# testing/geom : geometry decision framework

Answers geometric questions about small block configurations quickly and reliably.  Pure Python (3.10+, no deps)
plus the existing Lean binaries.  Run everything from this directory.

| file | role |
|---|---|
| `model.py` | exact Python mirror of the model's STATIC rules: signals (quasi-connectivity, strong power), conductors, `piston_signal`, `is_pushable`, the structure resolver (slime/honey, 12 limit, ordering), `check_if_extend` event decision, update/shape neighbourhoods, D4 symmetry helpers |
| `XCheck.lean`, `xcheck.py` | cross-check harness: random worlds -> Lean model vs `model.py`, line-by-line diff |
| `oracle.py` | dynamic oracle: `run(world, triggers, ticks)` runs the real engine (`lean/.lake/build/bin/umtest`, memory-capped) and returns per-tick worlds, block events, writes |
| `search.py` | query layer: candidates, exact packings, reachability filter, symmetry dedupe, enumeration, `Query`, `engine_search`, `exhaustive_optimum` |
| `kl.py` | K and L numbers as short queries (`python3 kl.py K`, `Lverify`, `L [rounds]`) |
| `examples.py` | three example queries |

## Writing a query
1. Build a base world: `dict pos -> block`, blocks are tuples (`Obs('east')`, `Piston('up', sticky=True)`, `RS`, `SAND`, `SLIME`, ...; see `model.py`).
2. Pick a decision method:
   * **Static, exact** (signals, pushability, resolver result, which events a recheck queues): call `model.py` directly, e.g.
     `piston_signal(w, p, f)`, `resolve(w, p, dir, extending) -> (ok, to_push, to_destroy)`.
   * **Which placements / replacements matter:** `candidates(...)`, `piston_candidates(...)`, `single_changes(world, region, palette)`, `enumerate_worlds(...)`.
   * **Maximise a count of non-overlapping pieces:** `max_domino_packing(cands)` (exact matching, pistons = {base, head} dominoes)
     or `max_packing(cands, foot)` (exact branch and bound, any footprint) -> static upper bound.
   * **Dynamic ("what really happens in N ticks"):** `oracle.run(world, [('poke', pos, block) | ('fire', pos) | ('update', pos)], ticks)`; score the `Trace`.
   * **Optimise on the engine:** wrap candidates + a `to_world(S) -> (world, triggers)` + a score in `Query`; `engine_search(q)` returns
     (value, set, static_bound); value == bound means PROVEN optimal, otherwise close the gap with `exhaustive_optimum(q, found+1)`.
     Template: `kl.py:L_query` (about 6 lines).
3. Symmetry: pass `group=D4` to `dedupe/enumerate_worlds` for STATIC questions only (horizontal rotations/reflections; y is never mixed because of
   quasi-connectivity, `check_symmetry` in xcheck confirms 0 violations).  Anything run on the engine uses `IDENTITY`: update order W,E,D,U,N,S,
   shape order, HashMap iteration order and scheduling are not symmetric.  Orientation-sensitive cases (L numbers per source facing) are kept explicit.

## Guarantees
* `model.py` equals the Lean definitions on 1500 random worlds (293k cells, 90k resolver calls, 3k recheck-event decisions, 0 differences;
  `python3 xcheck.py N seed`, default 300 worlds ~45 s).  Checked: signalAt, hasNeighborSignal, pistonSignal x6 facings, isPushable (all 72 argument
  combinations), resolve (ok flag AND toPush/toDestroy lists in order, extend+retract, 6 dirs), checkIfExtend events, UPDATE/SHAPE order.
  Random worlds include slime/honey stress boxes (hit the 12-block limit) but no moving-piston blocks.
* Dynamic answers (`oracle.py`) are the Lean engine's own (same binary as `umtest`); `Tick.oos` reports out-of-scope runs.
* K = exact (matching).  L = engine-verified lower bound + static upper bound; proof of optimality only when they meet or the exhaustive pass closes the gap.

## Limits
* Static mirror has NO dynamics (moving blocks, ticks, observer timing, retraction with a moving piston at head+1; `check_if_extend` asserts none present).
* `max_domino_packing` assumes candidates are independent (true for K/L: pistons emit no signal and are not conductors); `Query.static_optimum` is
  only a bound if placements interact (e.g. observers, slime in the structure) -- use the engine.
* Hill-climbing/random search is heuristic; "optimal" claims need bound == value or exhaustive enumeration.
* Scan area of umtest follows the machine (bbox + 16); worlds are Z^3 without height limits; note-block instruments beyond harp/basedrum/hat/bass are not generated.
* Each engine call is a process (~0.05-0.3 s); `run_many` is parallel (8 threads, 8 GB cap each).
