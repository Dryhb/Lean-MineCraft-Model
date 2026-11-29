#!/bin/bash
# two-row slime layouts, power under row 0 (y=-1) and above row 1 (y=2)
cd "$(dirname "$0")"
for L in "E.W/LLL" "EW./LLW" "E.W/LLE" "EL.W/.LLL" "E.W/L.W" "W.E/LLL" "EW/LL" "E.W/LWL" "ELW/LL." "E..W/LLLL" "EL.W/E..." ; do
  timeout 1500 python3 rows.py "$L" 14 1 200 2>&1 | grep BEST
done
