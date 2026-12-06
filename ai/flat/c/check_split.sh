#!/bin/sh
# The engine of the split build must be the locked, validated engine: engine/umengine.h body == umflat.c lines 20-908.
cd "$(dirname "$0")"
a=$(sed -n '/===== verbatim umflat.c 20-908 =====/,$p' engine/umengine.h | sed '1d;$d' | sha256sum)
b=$(sed -n 20,908p umflat.c | sha256sum)
[ "$a" = "$b" ] && echo "engine/umengine.h == umflat.c 20-908 (locked engine)" || { echo "ENGINE DIFFERS FROM THE LOCKED umflat.c"; exit 1; }
