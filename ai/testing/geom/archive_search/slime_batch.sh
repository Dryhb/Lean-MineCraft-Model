#!/bin/bash
# Slime row-machine exploration with magic power (rows.py): fastest period per layout.
cd "$(dirname "$0")"
for L in "ELW" "ELLW" "EL.W" "eL.W" "E.W/LLL" "EW/LL" "E.W/L.L" "ELe" "eLW" "LEW" "ELWL" "E.WL/LLL." ; do
  timeout 900 python3 rows.py "$L" 12 1 150 2>&1 | grep BEST
done
