#!/bin/sh
# umlong: drv_long.c on the raw Core_slimestone copy, world box 1000^3 (~20 GB St address space; resident ~15 GB: the 12 GB cell array + BE heap); run with ulimit -s unlimited (engine keeps a MAXTK-sized array on the stack).
cd "$(dirname "$0")" && gcc -O3 -march=native -DBX=1000 -DBY=1000 -DBZ=1000 -DMAXBE='(1<<26)' -DMAXTK='(1<<20)' -DMAXEV='(1<<20)' -DMAXUP='(1<<20)' -w -o umlong drv_long.c && echo built umlong
