# Pin-hole-1 vertical brute force (Proof_projects.txt, part 3)

Column x=z=0: `P0` (piston up, y0) / `S1` (sticky piston down, y0+1) / tower of blocks going up (y0+2 ...).
Trigger: redstone block under P0 for 1 gt. An attempt = one tower, simulated with the Lean engine until it is
**dead** (no tick/event/moving block pending), **repeats shifted** (flying machine), repeats in place, or hits `--tmax`.

## Files
- `ai/lean/UM/BruteMain.lean` -> exe `umbrute`: persistent worker, simulates batches of raw indices, prunes, RLE-encodes results.
- `pinhole.py`: driver (runs 1-8, progress bar, results, estimates, consent, SQLite, resume).
- `pinhole.sqlite3` (created at first start), `pinhole.log` (worker stderr).

## Runs (a run never repeats the previous one: a tower must contain a new block)
| run | blocks | new | max height |
|---|---|---|---|
| 1 | observer down/up | both | 11 |
| 2 | 1 + note block, glass | nb, gl | 11 |
| 3 | 2 + lamp | la | 11 |
| 4 | 3 + sandstone | ss | 11 |
| 5 | 1 + piston up, air | pu, ai | `--lmax-b` (12) |
| 6 | 5 + piston down | pd | same |
| 7 | 6 + redstone block | rs | same |
| 8 | 7 + note block | nb | same |

Order: 1-2-3-4 in series, then 5-6-7-8. After each run: results (flying machines, attempts/s, outcome and death-time
statistics), then an estimate (attempts, time, measured on a ~1.5 s sample) and a y/n question. `n` on run 2-4 jumps to run 5,
`n` on 5-8 (or after run 4 -> 5) exits. Ctrl-C pauses (saves the chunks in flight, <~1 s).

## Index = state (resume)
Tower digits bottom -> top (base k, little endian); raw index = (sum of k^l, l < L) + sum d[i] k^i.
Series A digits: 0 observer down, 1 observer up, 2 note block, 3 glass, 4 lamp, 5 sandstone.
Series B: 0 observer down, 1 observer up, 2 piston up, 3 air, 4 piston down, 5 redstone block, 6 note block.
Workers take ranges [lo,hi) of the index; the finished ranges are in table `chunks`, so a restart simulates only the gaps.
Table `chunks(run, lo, hi, data)`: zlib of one byte per raw index: 0-239 = dead after that many gt, 240 = dead after >= 240,
250 flying machine (shown as gt = -1), 251 loops in place (byte only, no `special` row), 252 undecided at tmax, 253 out of scope, 255 pruned (not simulated).
Table `special(run, idx, tower, code, gt, info)`: every non-dead outcome with its tower (`od.ou.gl`, bottom first) and
`p=period t0=start v=dx,dy,dz zt=0-tick count`.
`python3 pinhole.py --lookup 3 od.ou.gl` (or an index) and `--status` read the database.

## Optimizations
Measured with `umbrute`'s `P lo hi` profiler (single process, run 2 indices 5.0e6..5.004e6) and 20 s runs of the driver on a scratch db:
| step | effect |
|---|---|
| flatten the engine state after every tick (`absorb`: `world`/`beMap`/`tickerAt` are layered closures, one layer per write; the ghost log is write-only so it is dropped) | 2.0x per tick, results bit-identical |
| repeat detection with an order-independent hash prefilter, exact `snap` check only on a hash hit | ~10% of the tick time -> ~3% |
| loops in place (half of all attempts) are only a byte in `chunks`, no `special` row (was 2 million rows per run, main-thread INSERTs) | no DB blow-up |
| series A pruning (below) | 3-4x fewer attempts |
| workers in their own session | Ctrl-C reaches only the driver (before, it killed the workers: "worker died") |
Late part of run 2 (590k indices): 84 s -> 14 s (6x), i.e. ~42k raw indices/s, 12.6k simulated attempts/s (the surviving towers are the long-running ones).
Remaining cost = the engine itself (`serverTick`, ~76% of the samples; ~19 us per tick): not touched.

Pruning ([H] = necessary conditions I derived, not proved in Lean; pruned towers are stored as byte 255):
- opt 1 / opt 2 (series B, and the height/push limit): see above.
- series A: a flying machine must keep extending P0 (S1 faces down and can only shuffle P0). The trigger is gone and the cells beside/below P0 stay empty,
  so P0 can only be re-powered by quasi-connectivity from the cell above S1, i.e. `d0` = observer facing up, or `d0` a conductor (note block, lamp, sandstone) with `d1` = observer facing up.
  Other towers are skipped. Check against the engine: `printf 'C lo hi\nQ\n' | umbrute 0 4 12 11 400 64` simulates pruned towers and counts those that extend P0 twice or more:
  0 violations on ~140k pruned towers of runs 1-4 (and 24-50% of the kept towers do extend P0 again, so the rule is not vacuous). `--no-s1-prune` switches it off.
- not opt 3, no prefix sharing: in series A the first push reads the whole column, so a read-set cut gives nothing.

## Estimates
The estimate of the next run now runs all workers for `--est-sec` (6 s) on random unpruned attempts (before, the benchmark result was thrown away by the compiler,
so the time was ~0). It includes SMT/memory contention (the CPU has 6 cores, 12 threads).

## How to run (carefully)
Build once (memory-capped, already built):
`cd ai/lean && systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 lake build umbrute`

Run, capped and low priority (12 cores here: the default uses cores-2 workers; each worker is small, ~tens of MB):
```
cd ai/testing/pinhole
systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 nice -n 10 python3 pinhole.py --workers 8
```
Options: `-y` (accept all runs, no prompts), `--tmax 400` `--y0 64` `--lmax-b 12` `--chunk-sec 0.5` `--start-run N` `--db FILE`. Changing `--tmax/--y0/--lmax-b`
for a run already in the database is refused (results would mix); use another `--db`.
Disk: roughly 1 byte per raw index before compression (run 4: ~0.4 GB raw, far less zlib'd; run 8 raw space 1.6e10).

## Caveats
- Never executed yet (only compiled; index encode/decode checked). First run = run 1, only 4094 raw indices.
- Coordinates matter for the model's HashMap order (ASSUMPTIONS L1): `--y0` is a modelling choice.
- Trigger = redstone block pulse of 1 gt; the observer-pulse variant is not implemented.
- Runs 5-8 height cap (12) is a choice: the push limit alone does not bound towers that contain pistons.

## C engine mode (`--engine c`, 2026-12-05) — fast, umbrute stays the ground truth
`python3 pinhole.py --engine c --workers 12 [--check-frac 1e-4] [--only-run N]` (build the C engine once: `ai/flat/c/build.sh`).
- The locked C engine `ai/flat/c/umflat` computes every chunk (~40-60x faster than umbrute).
- `umbrute` then RE-RUNS: every notable result (byte >= 240 except 251: dead >= 240 gt, FLYING, undecided, out of scope,
  and 254 = the C build overflowed its fixed sizes) and a random fraction `--check-frac` (default 1e-4) of all other
  indices (dead < 240 gt, loops in place, pruned). The byte stored is umbrute's; `special` rows come from umbrute only.
- A C/umbrute difference: printed as CRITICAL, stored in table `cmismatch(run, idx, c_code, lean_code)`, umbrute's value kept.
  Counts per run in table `ccheck(run, forced, sampled, mismatches)`; `--status` / the run report print them.
- NOT re-run: the unsampled dead / loop / pruned bytes. They are trusted from C (see ai/flat/README.md, LIMITATIONS).
Validation (2026-12-05, all 12 threads, fresh db, compared with this pinhole.sqlite3 made by umbrute):
| run | raw indices | umbrute att/s (wall) | C mode att/s (wall) | result |
|---|---|---|---|---|
| 1 | 4,094 | 2,967 (1 s) | 44,026 (0.1 s) | bytes, specials, histogram identical |
| 2 | 5,592,404 | 7,813 (715 s) | 610,464 (9 s) | identical |
| 3 | 61,035,155 | 10,576 (1840 s) | 505,451 (30 s); 706,020 without S1 pruning (78 s) | all 19,455,498 towers umbrute simulated: identical (*) |
| 5 | 22,369,620 | 4,715 (313 s) | 408,228 (3.6 s) | identical, 264 flying machines identical |
(*) the stored run 3 was partly made before the S1 pruning existed (4,113,281 towers simulated there are pruned in a new
run, a harmless setting difference): re-run with `--no-s1-prune`, every byte umbrute simulated matches. Runs 1-2 were made
without S1 pruning: compare them with `--no-s1-prune`. 0 C/umbrute mismatches in 14,385 re-runs (266 notable + 14,119 random).
Overhead of the re-runs (bench `ai/flat/c/bench_checks.py`, 1 process): forced re-runs ~0-2 %, `--check-frac 1e-4` ~ +1 %.
GUI (2026-12-05): engine `umflat-c` in the BF problems registry (Simulator model dropdown); BF manage passes
`--engine umflat-c --check-frac ...` from the problem's [launcher]. Problem `bruteforce/problem/pinhole_c` = copy of
`pinhole` with only the simulator changed (db `pinhole/pinhole_c.sqlite3`, workers default = all hardware threads).
Binary since the split (2026-12-05): `ai/flat/c/umpinhole` (engine/ + drv_pinhole.c), byte-identical to the locked `umflat` (ai/flat/README.md, compare_split.py).
