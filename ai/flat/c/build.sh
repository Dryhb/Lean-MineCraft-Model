#!/bin/sh
# Build the C engine. Layout: engine/umengine.h (the engine, = locked umflat.c 20-908), engine/umrun.h (run/outcome layer),
# drv_*.c (problem drivers: decoding, enumeration, setup). Outputs:
#   umflat      : locked reference build of umflat.c (pin-hole), -O3 + PGO      (validated 2026-12-05, kept as the reference)
#   umflat_big  : locked umflat.c, generic test box 192^3 (check_cases.py)
#   umpinhole   : drv_pinhole.c, pin-hole box, -O3 + PGO  (byte-identical to umflat: compare_split.py)  <- used by pinhole.py
#   umpinhole_x : drv_pinhole_x.c = umpinhole + series C (45 blocks) + fixlen; used by pinhole.py --engine umflat-cx
#   umcases     : drv_cases.c, test-case driver, box 192^3
#   umcube      : drv_cube.c, N blocks in a size^3 cube (problem/cubic_force), box 30^3
#   umcube_memo : drv_cube_memo.c + engine_memo/ (engine copy with access recording): umcube + the exact access memo (byte-identical output, faster)
#   umcube_lazy : drv_cube_memo.c -DLAZYSEARCH: trace-guided (lazy) search, driven by testing/bruteforce/lazyrun.py (mode Y)
#   umpost      : drv_post.c, post analysis (testing/bruteforce/postanalysis.py): every trigger of a block set -> flying period / displacement, box 40^3
#   umshapes    : drv_shapes.c, 3D shape problems (problem/two_way_44), box 30^3 = 16^3 world + 1 + margin 6
set -e
cd "$(dirname "$0")"
./check_split.sh
TRAIN="1 7 64 12 400 64 1 B 3 100000|1 5 16 12 400 64 1 B 4 50000|0 5 16 11 400 64 1 B 5 50000|0 6 32 11 400 64 1 B 6 30000"
pgo() {   # pgo OUT SRC
  P=$(mktemp -d)
  gcc -O3 -march=native -fprofile-generate -fprofile-dir="$P" -o "$1" "$2"
  echo "$TRAIN" | tr '|' '\n' | while read -r a; do ./"$1" $a 2>/dev/null; done
  gcc -O3 -march=native -fprofile-use -fprofile-dir="$P" -fprofile-correction -Werror=missing-profile -o "$1" "$2"
  rm -rf "$P"
}
pgo umflat umflat.c
gcc -O3 -march=native -DBX=192 -DBY=192 -DBZ=192 -DMAXBE='(1<<20)' -o umflat_big umflat.c
pgo umpinhole drv_pinhole.c
pgo umpinhole_x drv_pinhole_x.c
gcc -O3 -march=native -DBX=192 -DBY=192 -DBZ=192 -DMAXBE='(1<<20)' -o umcases drv_cases.c
[ -f drv_cube.c ] && gcc -O3 -march=native -DBX=30 -DBY=30 -DBZ=30 -o umcube drv_cube.c
[ -f drv_cube_memo.c ] && ./check_memo_split.sh && gcc -O3 -march=native -DBX=30 -DBY=30 -DBZ=30 -o umcube_memo drv_cube_memo.c
[ -f drv_cube_memo.c ] && gcc -O3 -march=native -DBX=30 -DBY=30 -DBZ=30 -DLAZYSEARCH -w -o umcube_lazy drv_cube_memo.c -lm
[ -f drv_shapes.c ] && gcc -O3 -march=native -DBX=30 -DBY=30 -DBZ=30 -o umshapes drv_shapes.c
echo built umflat umflat_big umpinhole umpinhole_x umcases $( [ -f drv_shapes.c ] && echo umshapes ) $( [ -f drv_cube.c ] && echo umcube )
[ -f drv_post.c ] && gcc -O3 -march=native -DBX=40 -DBY=40 -DBZ=40 -o umpost drv_post.c
