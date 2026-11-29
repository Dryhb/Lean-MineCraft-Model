# Item 3: flying machines with a single power source (PAUSED 2026-11-29, user: no further work for now)

## Results
- `UM.Facts8.f_qc_self_push` [P] (lean/UM/ModelFacts8.lean): a redstone block can power a piston by QC while
  sitting on the slime that piston pushes, so it is dragged by the piston it powers (caterpillar mechanism).
- `UM.OneSource.f_one_rs_fm` [P on a box] (lean/UM/OneSourceFM.lean): VERTICAL 3-piston fm, only source = one
  redstone block placed at (1,2,0): sticky piston (0,2,0) facing down, piston (1,0,0) facing up, sticky piston
  (2,0,0) facing down, slime (0,1,0) and (1,1,0). Climbs 1 block / 9 gt, no 0-tick. Kernel check compares the world
  on a box (tick 13 = tick 4 shifted up, tick 22 = tick 13 shifted); the full ValidFMI / Obs.Eq statement is NOT
  proved. Confirmed by the user in game and with the GUI tester (test case 30).
- Searches: 2 pistons + 1 source + slime (research/search2p1s): 4×2×2, 3×3×2 (≤ 3 slime), 6×2×1 (≤ 4 slime),
  233 M configs, 0 fms. 3 pistons + 1 redstone block (research/search3p1rs, `umsearch3`): 57 hits in 3×3×1, all
  vertical; none in 3×2×2 / 4×2×1. research/search2p1s_b: larger 2-piston search, stopped unfinished (no result).

## Open [H]
- Horizontal fm with one redstone block as only source (none found; user: probably very hard, paused).
- "A 2-piston fm needs ≥ 2 sources" (as strong as the single-source question: excludes 0 and 1 source).
- Full ValidFMI statement for the vertical machine (needs "cells outside a box stay air along the run").
