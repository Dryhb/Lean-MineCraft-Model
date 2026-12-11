# bench_115: ticks per second of the MC1.15/Core_tnt C engine

Benchmark of `ai/engines/MC1.15/Core_tnt` (validated bit-exact against the real 1.15.2 server code) on
`ai/testing/cases/10gt_e`, a 10-gt flying machine (2 sticky pistons, 2 slime, 2 observers) that moves 1 block per 10 gt in -x.

- `bench.c`: includes the case driver `c/drv_cases.c` (same parser and setup as `umcases`), runs the manual run
  (`fire 3 0 0`) with NO trace output and times only the `serverTick` loop. Box 4096 x 32 x 32, the world placed at the high-x end,
  so one run flies 4,080 blocks before leaving the box (code 254). `MAXBE = 2^20` as in `umcases` (each piston move uses a new
  block-entity slot; the default 2^15 stops a run at 32,767 ticks).
- `run.sh [repeats]`: builds `./bench` (gcc -O3 -march=native -ffp-contract=off) and runs it. Output per run:
  `ticks N seconds S ticks/s R end <reason> machine x-span ...`.

## Result (2026-12-11, AMD Ryzen 5 5500, one core, `nice -n 19`)
| run | ticks | seconds | ticks/s |
|---|---|---|---|
| 1 | 40,801 | 0.0113 | 3,617,595 |
| 2 | 40,801 | 0.0112 | 3,639,662 |
| 3 | 40,801 | 0.0113 | 3,604,914 |
| 4 | 40,801 | 0.0112 | 3,644,852 |
| 5 | 40,801 | 0.0120 | 3,395,001 |

About **3.6 million game ticks per second**, i.e. ~180,000 times real time (20 tps). The machine keeps its speed for the whole
run (4,080 blocks in 40,801 ticks = 1 block / 10 gt) and ends by leaving the C box, not by breaking.

Caveats: a 6-block machine is the cheapest kind of case (one piston event about every 5 gt, no entities); bigger machines,
long update chains or entities cost more per tick. Box setup is not timed. Each run is ~11 ms, so single runs are noisy.
