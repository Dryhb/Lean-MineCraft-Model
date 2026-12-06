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
| `drv_cases.c` -> `umcases` | test cases (umtest format, `T` mode) + `--classify` (run-layer outcome of a case) | yes |
| `drv_shapes.c` -> `umshapes` | geometry `shapes` (bruteforce/shapes.py tables): decode, centre in the world box, update one piston; world box via the win hook (249) | yes |
Validation of the split: `compare_split.py` = umpinhole vs umflat bytes on runs 1, 2, 5 in full (S1 pruning on and off) + 24 random
100k ranges of every run: 50.4M raw indices, 15.0M simulated, ALL IDENTICAL; speed equal (8.1 vs 8.2 us/sim). `umcases` vs `umflat_big`:
identical traces on all 45 saved cases. `check_shapes.py`: C/Python decoding identical (480 indices, every section), encode round trips,
positive control (case 44's static phase -> flying 250).
Shapes-specific limits (on top of the LIMITATIONS above; FLAGGED: start states have retracted pistons only, see BF_PROBLEMS_FEATURES.md): world box <= 16 per axis (C box 30^3); blocks: slime, honey, redstone block,
sandstone, glass, pistons (retracted; facings = the run's geometry.facings, prune mixed_facing native); 16 cells max per state; fuel 64 (umbrute's) while the Lean re-check (umtest) uses 100000.
