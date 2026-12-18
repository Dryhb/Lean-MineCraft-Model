# PL1 (fmdb FM-1161) long run on the 26.3 C engine

Machine: fmdb FM-1161 "Unidirectional Horizontal 4.648e-137 blocks/s" (Matthew Bolan, dutchen), litematic from the fmdb catalog.
Trigger: observer at (267, 0, 82) (from the min occupied corner), facing north, fired (scheduleTick 2 gt = umtest `fire` =
fmdb `starting_sequence` `update` on an observer). Same cell as the PL1 project's start observer (1555, 112, 62).
Added to the fmdb sidecar as `starting_sequence` (2026-12-17).

## Setup
- `c/engine/`: raw copy of `ai/engines/MC26.3/Core_slimestone/c/engine`; only edit: MAXTK / MAXEV / MAXUP made overridable
  (`#ifndef`), no behaviour change. `c/drv_cases.c` copied unchanged (its block parser is reused).
- `c/drv_long.c` -> `umlong start.txt fx fy fz seconds period`; `c/build.sh`: box 1000^3, MAXBE 2^26, MAXTK/MAXEV/MAXUP 2^20.
  Run with `ulimit -s unlimited` (the engine keeps a MAXTK-sized array on the stack) under a 26 GB memory cap.
- `lit2start.py`: litematic -> `start.txt` (295,588 blocks); gold_block / diamond_block -> sandstone (as PL1_example/analysis).
- [H] The fmdb litematic lacks 1,200 gold blocks of the PL1_example world (two layers of 600, y = 2 and y = 76 from the min
  corner; there: air). All other block counts are identical. This run uses the fmdb litematic.

## Run 2026-12-17 (`run_600s.log`)
| | |
|---|---|
| gt simulated | 7,925,433 |
| wall | 571.5 s (stopped early: code 254, block entity heap full at 2^26 = 67,108,864) |
| average | 13,867 gt/s (1 thread, Ryzen 5 5500) |
| fmdb period estimate | 1.411507e140 gt |
| fraction of the period | 5.61e-134 |

The engine never frees block entities (`bes` is append-only, ids are indices, as in the Lean model): about 8.5 per gt here.
A full 600 s needs MAXBE >= 2^27 (~2 GB more resident).
