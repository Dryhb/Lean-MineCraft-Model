#!/bin/sh
# Ticks-per-second benchmark of the MC1.15/Core_tnt C engine on ai/testing/cases/10gt_e (the 10-gt flying machine).
# Usage: sh run.sh [repeats]   (default 5). Builds ./bench (binary, not meant for git) and prints one line per run.
set -e
cd "$(dirname "$0")"
CASE=../cases/10gt_e
gcc -O3 -march=native -ffp-contract=off -DBX=4096 -DBY=32 -DBZ=32 -DMAXBE='(1<<20)' -w -o bench bench.c -lm
for side in low high; do ./bench $CASE/start.txt $CASE/trigger.txt 2000 $side; done   # 10gt_e flies -x: only "high" keeps flying
for i in $(seq "${1:-5}"); do ./bench $CASE/start.txt $CASE/trigger.txt 100000000 "${SIDE:-high}"; done
