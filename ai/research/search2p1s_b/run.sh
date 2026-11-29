#!/bin/sh
BIN=/home/dryhb/Documents/MC/AI/Ultimate_Model/ai/lean/.lake/build/bin/umsearch
W=10
for job in "3 3 1 6" "4 3 1 5" "5 2 1 6"; do
  set -- $job
  tag="box$1x$2x$3_s$4"
  for w in $(seq 0 $((W-1))); do nice -n 10 $BIN $1 $2 $3 $4 $W $w 60 > "$tag.w$w.txt" 2>&1 & done
  wait
  grep -h FOUND $tag.w*.txt > "$tag.found"; grep -h DONE $tag.w*.txt | awk '{s+=$5} END {print s}' > "$tag.tried"
done
echo ALLDONE > done.txt
