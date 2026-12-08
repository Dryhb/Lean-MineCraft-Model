#!/bin/sh
# Oracle check of c/engine/umvox.h: vox_test generates N seeded queries, answers them in C; oracle/CollideCheck.java answers
# them with the real 26.3 classes; outputs must be identical (doubles compared as raw bits). Usage: ./vox_check.sh [N] [SEED] [NPU]
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
gcc -O2 -ffp-contract=off -o "$T/vox_test" vox_test.c -lm
"$T/vox_test" gen "${1:-200000}" "${2:-1}" "${3:-400}" > "$T/q.txt"
"$T/vox_test" run "$T/q.txt" > "$T/c.txt"
../oracle/run.sh CollideCheck "$T/q.txt" > "$T/j.txt" 2>/dev/null
n=$(wc -l < "$T/c.txt"); m=$(diff "$T/c.txt" "$T/j.txt" | grep -c '^[<>]' || true)
echo "vox_check: $n query lines (java $(wc -l < "$T/j.txt")), $m mismatching lines"
rm -rf "$T"
[ "$m" = 0 ]
