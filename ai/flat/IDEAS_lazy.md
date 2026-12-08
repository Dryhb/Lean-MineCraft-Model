# Ideas for the lazy search (umcube_lazy / lazyrun.py), 2026-12-08

All gains below are estimates [H] from the measurements in README.md ("umcube_lazy / lazyrun.py"). Only exact ideas are listed (every one keeps
the result set unchanged); "exact" is checked with `testing/bruteforce/lazycheck.py` (N=4 counts, N=5 flying set) plus equal run/full/pass counts on a fixed N=6 task range.

Where the time goes (N=6, one thread, 1.5-2.3 CPU-us per run, measured with a TSC counter): full states passing the prunes 50% of the time
(10.3k cycles/run, 41% of the runs), dead ends (< N blocks read) 40% (6.4k cycles, 50% of the runs), full states failing a prune 6%, count-cuts 2%.
Dead ends at N-1 blocks are 92% of all dead ends; about half of them sit under a state whose last block is free (inevitable), the other half
have a forced last-block class (RSB / N-S piston / support) and mostly 0-2 further reads.

## Open follow-ups from the N=6 result (2026-12-08)
- 7,244 N=6 states ended with outcome 249 (left the 16^3 world box before a shifted repeat was seen, gt 50-90): re-simulate them in a larger box (they are in `testing/shapes/lazy_20261208/N6/states_249_left_world_box.txt`); some may be real fast flying machines [H]. The index search treats 249 the same way, so the index run 5/6 DBs have the same blind spot.
- The N=6 update-root results (run 6) contain 1452 period-10 and 15 period-17 orbits. The fire-started 10gt_e (no redstone block) is outside run 6's trigger model; the observer-fire search (`LZFIRE=1`, roots = observers, no redstone block needed, `updated_powered` dropped, east-west mirror only because the north-south mirror is not an engine symmetry for fire starts) is run 7 of problem `cubic_force_lazy`, started from the GUI (BF manage launcher -> `lazyrun.py --db DB --start-run 7`; checkpointed every minute, resumable).

## To reach "run 6 under 10 minutes" (needs about x1.25 on the current ~12.5 min)
1. **Engine snapshots at tick boundaries** (largest, about x1.5-2 [H]). Every run replays the engine from tick 0 although the DFS only changed the LAST decision.
   Save the sparse engine state (touched cells via `tlist`, `bes[0..nbes)`, `tickers`, `pendingT`, queues, scalars) at the start of each tick and, after a
   backtrack, resume at the start of the tick that contains the changed decision. Decisions fire deep inside nested engine calls, so resuming mid-tick is impossible;
   tick granularity is enough because most reads happen in ticks 0-3. Needs an audit of every mutable field of `St` (engine_memo is the editable copy);
   proof of exactness = identical run/full/pass counts and identical state lines on N=4,5 and on a fixed N=6 task range.
2. **Evaluate the leaf prunes when the N-th block is decided** (slime_adjacent / plain_attached / trapdoor_observed fail for 11-13% of the full states, source_useful 0.8%,
   updated_powered 0.5%): abort the run at once instead of after the whole simulation. At most about 6% of the time.
3. **Cheaper `placementPrep`** (about 4% of the time, called once per full state; the grids it fills are mostly already known from the decision trail).
4. Small: PGO (+3% measured, not worth the build complexity), 11 workers + 1 core for the master, `taskset` pinning, huge pages.

## Beyond (N=7 is about 5e11 update-root runs [H], about 2 days now; needs >= x300)
5. **Attribute-level lazy decisions** (research, exact if done right, potentially orders of magnitude). Today the first read of a cell chooses one of 25 codes.
   Most engine reads only look at part of the block state ("is it air", "is it a piston", its facing, extended, powered ...). Make the decision on demand per
   attribute (first `air or not`, later `type`, later `facing`), so the tree branches over what the engine actually used and the K=25 fan-out shrinks
   to the number of distinguishable behaviours. Needs the engine accessors (`TY`, `FA`, `cget` call sites) to go through a refinement hook; each leaf then stands
   for a whole set of concrete labellings (to be expanded at the end, with the prunes applied on the expanded set).
6. **Reuse across N**: every dead end with N-1 blocks and 0 further reads is exactly a run that the (N-1) search already did (same labels). Keeping the
   (N-1) outcomes keyed by structure would avoid re-simulating them (about 11% of the sampled N=6 runs are such dead ends [H]); the key is the canonical structure id.
7. **Resumable runs**: task = (piston code, prefix of branching decisions); the queue plus the per-task statistics fit in a small file. Dump it every minute so a
   stopped run continues (not implemented: lazyrun.py keeps the queue in memory and appends found states to `states.txt` as they arrive).
8. **GUI / DB integration**: store the lazy results in the sqlite DBs (special table: structure id + code + gt) and show them in the GUI as problem set `cubic_force_lazy`
   (a task list instead of an index range, progress = finished tasks / queue estimate).
9. **Exact lemmas for N=7 that need Lean or exhaustive proofs**: e.g. necessary conditions on the last block (position classes for RSB / N-S piston, derived
   from the leaf prunes) as early cuts when more than one block is missing; stronger count rules proven from the engine model. Anything unproven must be
   flagged [H] and approved by the user first (no probabilistic / heuristic prune).
10. A different machine: only 6 physical cores here, SMT gives +6%. 4x the cores = 4x the speed, nothing else is that cheap; N=7 on 64 physical cores would be about 5 h if the scaling stayed linear (50 h x 6/64) [H].
