# ai/flat — flat (allocation-free) engine work

Goal: a fast engine for brute-force searches (CPU, later GPU) whose results stay trustworthy because it is
**proved equal to the Lean model** (`UM.serverTick`). Planned layout:

- `c/` — **UNTRUSTED** C prototypes (speed measurements, layout experiments, later the CUDA port). Nothing here counts
  as a result on its own.
- (planned) `ai/lean/UM/Flat/` — the flat engine written in Lean (fixed arrays, small ints) + the equality proof
  against `UM.serverTick` on the search domain. The C/CUDA code would then be a line-by-line copy of that Lean code.

## LOCKED CHECKPOINT: c/umflat.c = CPU engine v2 (2026-12-05, sha256 5dff6ac7470d9fcc..., file read-only)
Working C rewrite of the Lean kernel for the cases tested below (empirical agreement, NOT a proof [H]). Do not edit:
later work goes in new files. Build: `c/build.sh` (umflat = -O3 + PGO, umflat_big = test box).
Verification of the locked build:
- 44/44 saved test cases (incl. PL2 by name) equal to Lean `umtest`, world + ghost log every tick (`check_cases.py`);
- pin-hole towers equal to Lean `umbrute`, byte per raw index: 72,024 (10k per run 1-8, `sample_runs.py`) + 176,114
  (six larger ranges, `crosscheck.py`), 10 flying machines included; 0 mismatches.
Speed: 0.73 us/gt per core (-O3 + PGO; -O2 0.87, -O3 0.82); x40-50 over Lean per core.
CPU = Ryzen 5 5500, 6 cores / 12 threads: 6 processes ~604k sims/s, 12 ~749k (SMT +24%), 16 ~729k -> use 12.

## c/umflat.c (2026-12-05)
Line-by-line transcription of `UM/{Basic,Block,State,Resolver,HashOrder,Engine,Tick}.lean` + the pin-hole driver of
`UM/BruteMain.lean` (simulate / keep / unrank, same outcome bytes). Same function names, same fuel argument
(out of fuel / setOos => abort => code 253). Extra code 254 = the prototype's fixed box/arrays overflowed.

    cd ai/flat/c && gcc -O2 -march=native -o umflat umflat.c
    ./umflat 1 7 64 12 400 64 1 J lo hi > bytes     # one outcome byte per raw index (same as umbrute `J`)
    ./umflat 1 7 64 12 400 64 1 B seed n            # timing of n random unpruned attempts
    python3 crosscheck.py 1 7 64 12 400 64 1 lo hi  # compare with umbrute byte by byte (+ timings)

Cross-check 2026-12-05: 158,450 simulated towers (runs 3, 5, 6, 7, 8 settings; series A and B; 6 flying machines
included), 0 mismatches; total gt equal to the Lean `P` profile on the same range.

Speed (1 core): Lean `umbrute` ~21 us/gt, C ~1.5-1.8 us/gt => x14-15 per core. 12 processes: ~350k sims/s
(series B k=7), vs ~18k sims/s for the run-8 pinhole.py search.
Remaining cost is the engine's own work (~29 shape updates + ~31 update-queue pushes per gt), not memory layout
(box size and -O3 change < 6%).

### Saved test cases (2026-12-05)
`c/check_cases.py` reruns every `ai/testing/cases/*` on a fresh Lean `umtest` and on `umflat_big T` (generic mode =
TestMain: pokes, fires, updates, pulses, auto observer runs, fuel 100000) and compares every tick's world + ghost log of
the traced run, and match/best/score/oos of every run. Build the test binary with a big box and BE cap:

    gcc -O2 -march=native -DBX=192 -DBY=192 -DBZ=192 -DMAXBE='(1<<20)' -o umflat_big umflat.c && python3 check_cases.py

Result: 44/44 cases equal (PL2 obsv triug, 600 gt: Lean 161 s, C 1.1 s).

### Footprint / profile (pin-hole, series B k=7)
Box 8x256x8 = 16,384 cells; St = 2.2 MB (mostly the BE heap: 32,768 x 40 B). Really used per attempt: <= 19 cells,
all on the column x=z=0, y in y0-3..y0+17; <= 132 BEs allocated (<= 8 live), <= 10 ticks, <= 6 events, <= 21 queued
updates. A 4x smaller box gives ~2% (cost is per update, not per box cell).
Profile (gdb sampling, -O2): neighbour-update queue (addAndRun/runUpdates/innerRun/runNext, 48 B entries) ~40%,
Pos arithmetic + box index ~13%, snapshot sort ~11%, signal reads ~7%, unrank/keep ~6% (B mode only).

### v2 (2026-12-05): grid-index positions, 8-byte queue entries run in place, unsorted snapshot hash
Positions are grid indices (relative = add an offset); every written cell must stay >= MG=6 cells from the box faces
(else 254). Queue entry = {int32 index, uint32 packed}: flags < 1024, 0 <= limit < 1024 (else 254), source BType < 16.
Pin-hole box now 16x256x16 (x, z in [-8, 7]; writable x, z in [-2, 1]). Snapshot: order-free hash, exact set compare on
a hash hit (no sort).
Tests: 43/43 saved cases equal (PL2 exempt by default: far bigger than the brute-force targets); `sample_runs.py`
(10k simulated towers per pinhole run 1-8, 8 flying included): 0 mismatches.
Speed: 0.88 us/gt (v1 1.87); J ranges x2.4-2.7 over v1, x34-37 over Lean umbrute; 12 processes ~600k sims/s (v1 ~350k).
Profile now: queue (runNext/addAndRun/runUpdates/innerRun) ~31%, snapshot ~7%, keep/unrank ~9% (B mode), signals ~8%.

## GPU attempt — ABANDONED 2026-12-05 (sources + binaries in archive/gpu/, git-ignored)
Do not retry without a big new idea. What was learned (RTX 2060 6 GB, sm_75, CUDA 12.0):
- umgpu.cu: locked engine ported 1:1 (abort flag instead of longjmp; one thread = one tower, ~220 KB dense state per
  thread). Exact: 0 mismatches vs Lean on 248,138 towers, byte-equal to umflat on 600,593. Speed: best ~286k sims/s
  (3840 threads, block 64) = ~2 CPU cores; CPU umflat does ~749k on 12 threads.
- umgpu2.cu: 18 KB state (64-slot hash-table world, per-tick hash history + exact check by deterministic replay).
  Equally exact, but SLOWER (~186k). Not warp divergence (same tower on all 32 lanes was slower); the limit is
  per-lane scattered memory traffic. Only real fix: interleaved struct-of-arrays state = rewrite of every access [H].
- CPU + GPU together: ~1.07M sims/s (x1.4) — judged not worth the extra untrusted code.
- nvcc: inlining the whole recursive engine made ptxas take 15 min and > 20 GB RAM; `__noinline__` on the big engine
  functions -> 4 s builds. Stack 4 KB enough (2 KB crashes). GPU counters need admin (ncu ERR_NVGPUCTRPERM).

## Lean flat engine — ARCHIVED 2026-12-05 (archive/lean_flat/; was ai/lean/UM/Flat/, exe `umflatl`)
Archived: only tested, not proved, so no more trusted than umflat.c and 12x slower. To revive: copy back to
ai/lean/UM/Flat/ and re-add the `umflatl` lean_exe entry to ai/lean/lakefile.toml.
Function-by-function Lean transcription of the locked umflat.c (same box/index layout, fuel, unsorted snapshot + hash,
8-byte queue entries as two UInt32 arrays); imports nothing from the model; StateM over one record of arrays
(Lean updates them in place: measured 12 ns per array write, no copies). Same command line as umflat (J / B modes),
so `UMFLAT_BIN=.../umflatl crosscheck.py / sample_runs.py` test it. NOT proved yet (next step: prove = UM.serverTick).
Build: `cd ai/lean && systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 lake build umflatl` (~1 min).
Checks: byte-equal to umflat on 32,120 towers (raw 30,000,000..30,100,000); vs umbrute: that range + sample_runs
10k/run (72,024 towers, 7 flying): 0 mismatches.
Speed (B mode, run-8 settings, 200k towers, 1 core): umflatl 8.5 us/gt; umflat (PGO) 0.70 us/gt => C x12 faster;
umflatl vs umbrute x3.1-3.5. Profile (gprof on the generated C): every state update unpacks and rebuilds the whole
24-field record and every engine call allocates a (result, state) pair (~25 % malloc/free); Nat arithmetic is
out-of-line calls. Ideas (untested [H]): split St into small nested records, St -> St functions instead of StateM
pairs, UInt fields instead of Nat.

## C engine in production: pinhole.py --engine c (2026-12-05) — "valid within the assumptions below"
Use: see ai/testing/pinhole/README.md (C computes, umbrute re-runs every notable result + 1e-4 of the rest).
Full runs 1, 2, 3, 5 on 12 threads reproduce the umbrute database exactly (bytes, special rows, histograms; run 3
compared on every tower umbrute simulated) at 400-700k att/s vs 5-11k att/s for umbrute (x50-x80 wall).

### LIMITATIONS of the C build compared with the real runner (umbrute = the Lean model)
What is PROVED: nothing about the C. umbrute runs the Lean model itself (UM.serverTick, the object of every proof);
the C is an UNTRUSTED transcription, trusted only through tests [H]:
1. Trust: a result counts as Lean-verified only where umbrute re-ran it: all notable results (flying machines etc.)
   and the random sample. Unsampled dead / loop-in-place / pruned results are C-only. Sampling detects a SYSTEMATIC
   bug (one hitting a fraction q of results: missed with probability ~exp(-1e-4 * N * q); e.g. run 3, N = 61M:
   q >= 0.05 % is caught with > 95 %) but CANNOT catch a rare isolated bug, e.g. one real flying machine that C
   reports as dead. So "no flying machine in run X" is only as strong as the C + tests, not a Lean fact.
2. Fixed world box: 16 x 256 x 16 cells around the column (x, z = -8..7 relative to the column, y0 - 128 ..
   y0 + 127), and every written cell must stay MG = 6 cells inside: only x, z in -2..1 and y in y0-122..y0+121 can
   be written. Anything leaving that region -> code 254 (C cannot decide) -> re-run on umbrute (no wrong result,
   just slower). The Lean model has an unbounded world.
3. Fixed capacities (overflow -> 254 -> umbrute): 256 pending scheduled ticks, 256 pending block events, 2048 queued
   neighbour updates, 32,768 block entities per attempt (Lean never frees BE slots), 64 resolver entries, 1024 repeat-
   detection snapshots and 4M snapshot cells per attempt; queue entries pack flags < 1024 and update limit < 1024.
   None of these was hit in runs 1-8 samples or the full runs 1, 2, 3, 5 (0 overflows).
4. Scope: only the pin-hole driver (J/B modes, = BruteMain simulate/keep/unrank: fuel 64, same tmax/y0/pruning)
   and the generic test mode T. No proofs, no Flying.lean, no other searches; note blocks only with the harp /
   basedrum / hat / bass instruments (T mode refuses others). Pruning (keep) is transcribed too: a pruning bug would
   also be C-only (pruned bytes are sampled like the others).
5. Numbers: positions are box indices (32-bit), gameTime 64-bit, BS packed in 32 bits; Java HashMap order uses
   the absolute coordinates like the model (y0 matters, ASSUMPTIONS L1).
6. Validation so far: 44/44 saved cases tick by tick (C v2 lock), ~250k sampled towers vs umbrute, full runs 1,2,3,5
   (88M raw indices, 26.5M simulated towers) identical, fault injection detected. Never run: runs 4, 6, 7, 8 in full.

## Split build (2026-12-05): engine | run layer | problem drivers
The locked `c/umflat.c` stays the validated reference. The working C build is split (all in `c/`):
| file | role | problem-specific? |
|---|---|---|
| `engine/umengine.h` | THE ENGINE: verbatim copy of umflat.c lines 20-908 (block states, flat St, resolver, hash order, fuelled engine, serverTick). `check_split.sh` (run by build.sh) fails if it differs from the locked file. Optimise here, then re-validate. | no |
| `engine/umrun.h` | run layer: reset, snapshots, `um_classify` (dead / flying 250 / loop 251 / undecided 252, oos 253, overflow 254) + an optional per-tick win hook `um_win` (custom stop / win checks) | no |
| `drv_pinhole.c` -> `umpinhole` | pin-hole column: unrank, keep (prunes), setup, J/B modes. Used by pinhole.py `--engine umflat-c` | yes |
| `drv_pinhole_x.c` -> `umpinhole_x` | copy of drv_pinhole.c + series C (45 blocks of the engine in every orientation, no air) + `fixlen` (exactly n blocks). Used by pinhole.py `--engine umflat-cx` (runs 9-10 of problem/pinhole_c). Series A/B bytes identical to umpinhole (checked 200k indices each); series C = umbrute on all 2,070 indices of run 9 and a 3,000 slice of run 10 | yes |
| `drv_cube.c` -> `umcube` | N blocks in any cells of a size^3 cube (problem/cubic_force): placement rank x labelling x updated cell, native prunes (interaction range, >= 2 N/S pistons, a power source, a piston in reach of a source), same engine / run layer as umshapes. ~2e8 raw indices/s single thread | yes |
| `drv_cases.c` -> `umcases` | test cases (umtest format, `T` mode) + `--classify` (run-layer outcome of a case) | yes |
| `drv_shapes.c` -> `umshapes` | geometry `shapes` (bruteforce/shapes.py tables): decode, centre in the world box, update one piston; world box via the win hook (249) | yes |
Validation of the split: `compare_split.py` = umpinhole vs umflat bytes on runs 1, 2, 5 in full (S1 pruning on and off) + 24 random
100k ranges of every run: 50.4M raw indices, 15.0M simulated, ALL IDENTICAL; speed equal (8.1 vs 8.2 us/sim). `umcases` vs `umflat_big`:
identical traces on all 45 saved cases. `check_shapes.py`: C/Python decoding identical (480 indices, every section), encode round trips,
positive control (case 44's static phase -> flying 250).
Shapes-specific limits (on top of the LIMITATIONS above; FLAGGED: start states have retracted pistons only, see BF_PROBLEMS_FEATURES.md): world box <= 16 per axis (C box 30^3); blocks: slime, honey, redstone block,
sandstone, glass, pistons (retracted; facings = the run's geometry.facings, prune mixed_facing native); 16 cells max per state; fuel 64 (umbrute's) while the Lean re-check (umtest) uses 100000.

## umcube_memo / engine_memo (2026-12-08)
`c/engine_memo/` is a COPY of `c/engine/` (the locked engine) with exactly one change, the access recording (`St.rd`, `St.bitOf`; `c/check_memo_split.sh` checks that, `build.sh` runs it).
`c/drv_cube_memo.c` = `drv_cube.c` + an exact per-placement memo on top of it (binary `umcube_memo`, engine `umcube-memo-c`, problem `bruteforce/problem/cubic_force_memo`): a finished dead
simulation is cached under (updated piston t, accessed start blocks, their codes) and answers every later state of the same placement that agrees on them; non-dead results are never cached.
Output is byte-identical to `umcube` (modes Q/J; P = memo off; Y = memo on and every hit re-simulated, exit code 3 on a violation; R = research lines "idx byte gt accessed-mask").
Measured: C time x1.9 on 150 uniform random N = 6 chunks (2^30), x2.1 on the sim-dense start of run 5; full run 5 wall only x1.16 (driver bound). Checkpoint before this work: `archive/checkpoint_cubic_20261208/`.

## umcube_lazy / lazyrun.py: trace-guided (lazy) search (2026-12-08)
`c/drv_cube_memo.c -DLAZYSEARCH` (binary `c/umcube_lazy`, build line in this README's build note: `gcc -O3 -march=native -DBX=30 -DBY=30 -DBZ=30 -DLAZYSEARCH -w -o umcube_lazy drv_cube_memo.c -lm`)
enumerates labelled placements by RUNNING the engine on a partial state: the first read of an undecided cell decides it (air, or one of the K codes if the block budget N and the 4-cube allow it); backtracking = re-execution with the decision trail as a prefix. A run that ends with fewer than N decided blocks is dropped (an unread block cannot fly: lemma [H], same as the memo). Only runs with exactly N decided blocks are states.
* Same prunes as the index search, evaluated early (exact, every cut is a NECESSARY condition on every completion): count rules (>= 2 usable N/S pistons, RSB, support, observer) as option filters (`lzFeasible`, cached per 7-bit block signature), canonical mirror rule Sigma x >= 0, Sigma z >= 0 replaces the index mirror order (same orbit set: checked N=3 (24 orbits) and N=4 (outcome >= 5: 1158 orbits identical), N=4 low outcomes differ only where the index search drops states that read < N blocks).
* Validation: N=5 finds exactly the 12 flying orbits of the index search (gt 12 x4, 14 x4, 15 x4). Task splitting is exact (N=4: 52,660 runs / 14,796 full / 14,012 pass at every budget).
* Tree size (Knuth probes, importance sampling): N=5 1.0e7 runs, N=6 about 2.0e9 (+-4%), N=7 about 5e11 (+-7%). Index space for comparison (before the native prunes): 3.7e14 (N=5), 1.1e17 (N=6), 2.7e19 (N=7).
* Runner `testing/bruteforce/lazyrun.py N` (mode Y = persistent worker, work splitting by run budget; prints system CPU busy, CPU-seconds, average cores busy; speeds are per CPU-second, not per wall-second). Output dir `lazy_N<N>/` (states.txt, stats.json). In CLI mode it does not write the sqlite DBs (a state is (cell codes, labels, t, outcome, gt)); the GUI mode below does.
* **Full N=6 run (2026-12-08, `lazyrun.py 6`, nice 5, results in `testing/shapes/lazy_20261208/N6/`)**: 2.093e9 engine runs (probe estimate was 2.0e9), 1.423e9 full states, 1.183e9 pass the prunes; wall 837 s = 13.9 min, CPU 9,693 s, 11.58 of 12 hardware threads busy on average (system CPU 99-100% in every 15 s sample) = 2.5e6 runs per wall-second = 2.2e5 runs per CPU-second.
  Target "under 10 min" NOT reached (needs about x1.4; see IDEAS_lazy.md). Result: **1,467 flying orbits (mirror classes, outcome 250); by PERIOD (umpost): 10: 1452, 17: 15 (the 10gt engine variants ARE found; `flying.txt` lists period + structure; the "gt" column of states.txt is the detection time (10-20), NOT the period; an earlier version of this paragraph mixed the two up)**; 7,244 states left the 16^3 world box before a repeat (outcome 249, gt 50-90) and are listed in `states_249_left_world_box.txt` for a re-simulation in a bigger box.
  The 10gt_e case itself (`testing/cases/10gt_e`, 6 blocks, no redstone block, started by an observer FIRE) is not in this problem's space, because problem.toml only tries "one block update to one piston" (a design choice, `trigger` note). With `LZFIRE=1` umcube_lazy starts an observer by `scheduleTick(t, observer, 2)` (umtest `fire`): the exact 10gt_e state then gives outcome 250, period 10. Fire roots are searched in run 7 of problem `cubic_force_lazy` (see the update at the end of this section).
* Self-test: `testing/bruteforce/lazycheck.py` (20 s; N=4 counts for 3 splitting budgets, N=5 flying set = the index search's 12). `lazyreport.py N DIR [--db ...]` merges mirror images and lists flying orbits.
* Machine facts (Ryzen 5 5500, 6 cores / 12 threads): 1 thread 1.5-1.8 CPU-us per run; 6 workers 2.64e6 runs/s, 12 workers 2.8e6 runs/s (SMT gives only +6%); PGO gave +3% (not used).


### Update 2026-12-08 (evening): GUI runs, fire roots, post analysis, findings
* **GUI mode** `lazyrun.py --db DB --start-run R [--workers W] [--fresh]`: runs run R of problem `cubic_force_lazy` (BF manage launcher: script driver, options `--start-run` / `--workers`). N and the root kind come from the run (`geometry.count`, `trigger.kind` = `fire` -> observer roots, else piston update roots). Progress line (bar, % of the expected engine runs, runs/s, threads busy, flying so far, ETA) every 2 s.
  Flying machines go into the db through `lazyimport.py` (one row per mirror orbit; period / displacement from `umpost`), every minute as a PARTIAL run and at the end; Ctrl-C only sets a flag (clean stop). `checkpoint.json` in the out dir (`lazy_N<N>/`, written every minute and on stop) holds the totals, the unfinished tasks and the byte size of `states.txt`: a new start RESUMES (running tasks are redone, `--fresh` starts over; a checkpoint of another N / roots / threshold / engine binary is ignored).
  Only the flying (250) state lines are kept in Python memory: run 7 records >30 M states (outcome 249-251, `states.txt` > 1 GB); an earlier version scanned them all every 2 s while holding the GIL and starved the workers (CPU 100 % for 10 s, then idle); now ~99 % CPU throughout.
* **Run 7** = N=6, observer-fire roots (`trigger = { kind = "fire", at = "observer" }`, no redstone block, `updated_powered` dropped; contains the 10gt engine). Run 6 (update roots) + run 7 = both start kinds.
* **FINDING (north-south mirror) [H, measured]**: the north-south mirror is NOT an engine symmetry for fire / pulse starts (262 of the 1041 known flying block sets of run 6 change their flying fire / pulse triggers under it; update starts: 0 of 1041). East-west mirror and translation hold for all three trigger kinds (0 of 1041). So fire runs use the east-west rule only (`LSYMZ` off when `LFIRE`; ~1.5x the runs), their stored orbits merge east-west images only, and the post analysis merges east-west images only (option "merge N-S mirror" = old behaviour, exact only for update starts). Run 6 is unaffected.
* **FINDING (repeat detection) [H, measured]**: the snapshot of `engine/umrun.h` (`takeSnap`, also umflat.c) compares cells, the BE (progress, dir, extending) and pending ticks, but NOT what a moving piston carries (`BE.moved`), `cached`, `source`, `progressO`. Two states can look equal while a moving block carries a different block state (e.g. a powered observer), so the engine reports a periodic cycle that does not exist. Example (run 7, found by the user): `010pi_s.001sl.011sl.021ob_s.002sp_n.012ob_u`, fire at `021ob_s`: reported period 11, z+1; the Lean-oracle replay and the C engine without the cycle test show the machine moving one block and stopping. With the snapshot extended by those fields (scratch build, `engine/` untouched): run 6: 0 of 1467 flying block sets change; run 7 (partial, 990 block sets): 2 false positives. Not fixed in the locked engine. FINAL CHECK (`testing/bruteforce/leancheck.py`): all 2,763 flagged machines of runs 5-7 replayed with the Lean `umtest` (220 ticks, flying only if a period with displacement repeats >= 3 times at the end; median 21.6 cycles): 2,761 confirmed (same period and displacement as the C engine), 2 false cycles (both run 7, dead from tick 18), updated in the db (`code` 251/dead gt, info `NOT flying in the Lean model`; confirmed rows get `p t0 v` and the cycle count). Run 7 final: 9.46e9 engine runs, 5.37e9 pass the prunes, 4,747 s, 1,284 flagged -> 1,282 flying (1245 period 10, 37 period 17).
* **Post analysis** (`testing/bruteforce/postanalysis.py`, GUI tab "BF post analysis", C runner `c/umpost`, `drv_post.c`): collapses the results of a run into irreducible classes (try every trigger; block removal; block replacement; same-cycle merge), see testing/bruteforce/BF_PROBLEMS_FEATURES.md. Run 6: 24 classes (17 with the N-S merge).
