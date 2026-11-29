#!/bin/sh
# 2 pistons + 1 source (+ slime) flying-machine search, 11 workers (1 core left free), nice 10.
BIN=/home/dryhb/Documents/MC/AI/Ultimate_Model/ai/lean/.lake/build/bin/umsearch
W=11
for job in "4 2 2 3" "3 3 2 3" "6 2 1 4"; do
  set -- $job
  tag="box$1x$2x$3_s$4"
  for w in $(seq 0 $((W-1))); do
    nice -n 10 $BIN $1 $2 $3 $4 $W $w 40 > "$tag.w$w.txt" 2>&1 &
  done
  wait
  cat $tag.w*.txt | grep -c FOUND > "$tag.count"
done
echo ALLDONE > done.txt
