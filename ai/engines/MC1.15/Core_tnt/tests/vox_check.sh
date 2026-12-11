#!/bin/sh
# Oracle check of c/engine/umvox.h against the real 1.15.2 classes: vox_test generates N seeded queries (shapes of every table
# state, moving-piston shapes, unions, collide, joinIsNotEmpty) and answers them in C; oracle/CollideCheck.java answers them with
# the real classes; outputs must be identical (doubles as raw bits). Usage: ./vox_check.sh [N] [SEED] [NPU]   (env KEEP=dir keeps files)
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
gcc -O2 -ffp-contract=off -o "$T/vox_test" vox_test.c -lm
"$T/vox_test" gen "${1:-200000}" "${2:-1}" "${3:-400}" > "$T/q.txt"
"$T/vox_test" run "$T/q.txt" > "$T/c.txt"
nice -n 19 ../oracle/run.sh CollideCheck "$T/q.txt" > "$T/j.txt" 2>/dev/null
n=$(wc -l < "$T/c.txt"); m=$(diff "$T/c.txt" "$T/j.txt" | grep -c '^[<>]' || true)
echo "vox_check: $n query lines (java $(wc -l < "$T/j.txt")), $m mismatching lines"
[ -n "$KEEP" ] && cp "$T/c.txt" "$T/j.txt" "$T/q.txt" "$KEEP"/
rm -rf "$T"
[ "$m" = 0 ]
