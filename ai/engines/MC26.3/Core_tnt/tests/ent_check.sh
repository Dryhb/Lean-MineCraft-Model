#!/bin/sh
# Oracle check of c/engine/ument.h: ent_test generates N seeded entity scenarios (static worlds, moving-piston block entities,
# falling blocks; T = entity ticks without the landing branch, K = piston entity steps) and answers them in C;
# oracle/EntSim.java runs the REAL 26.3 entity code on a fake (non-server) Level. Per scenario the outputs must be identical
# (raw double bits) up to a C stop (253/254: e.g. the entity left the C box). Also `pure`: hasLargeCollisionShape + toAabbs
# of every table state + item max stack sizes. Minecart scenarios (Core_entities step 5): `L` = the oracle's ServerLevel fake
# (OldMinecartBehavior only ticks on a ServerLevel), `C` carts, T = full real entity ticks; share ENT_CARTS percent (default 40).
# Core_tnt: ENT_TNT = percent of PrimedTnt scenarios (`N` explicit TNT, `Q` TntBlock.prime with the random nextDouble := 0 on
# both sides; ticks stay below the fuse: explosions are outside the engine).
# Usage: [ENT_CARTS=P] [ENT_TNT=P] ./ent_check.sh [N] [SEED]
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
gcc -O2 -ffp-contract=off -o "$T/ent_test" ent_test.c -lm
"$T/ent_test" pure > "$T/cp.txt"; ../oracle/run.sh EntSim pure > "$T/jp.txt" 2>/dev/null
echo "pure: $(wc -l < "$T/cp.txt") states, $(diff "$T/cp.txt" "$T/jp.txt" | grep -c '^<' || true) mismatching"
ENT_TNT=${ENT_TNT:-0} ENT_CARTS=${ENT_CARTS:-40} "$T/ent_test" gen "${1:-2000}" "${2:-1}" > "$T/q.txt"
"$T/ent_test" run "$T/q.txt" > "$T/c.txt"
../oracle/run.sh EntSim "$T/q.txt" > "$T/j.txt" 2>/dev/null
python3 - "$T/c.txt" "$T/j.txt" <<'PY'
import sys
def split(f):
    d = {}; cur = None
    for l in open(f):
        l = l.rstrip('\n')
        if l.startswith('S '): cur = l; d[cur] = []
        elif cur is not None and not l.startswith('['): d[cur].append(l)
    return d
c, j = split(sys.argv[1]), split(sys.argv[2]); ok = bad = cut = 0
for k, a in c.items():
    b = j.get(k, [])
    if a and a[-1].startswith('x '): cut += 1; a = a[:-1]; b = b[:len(a)]
    if a == b: ok += 1
    else: bad += 1; print('MISMATCH', k)
print(f'ent_check: {len(c)} scenarios, {ok} identical ({cut} stopped early by the C engine), {bad} mismatching')
sys.exit(1 if bad else 0)
PY
rm -rf "$T"
