# 2 pistons + 1 source search (umsearch, lean/UM/SearchMain.lean)
Space: exactly 2 pistons (sticky or not, any facing, retracted) + 1 source (observer fired, or redstone block placed
as the trigger) + slime, face-connected, all in a box; ≤ 40 ticks; a find = state repeating shifted (v ≠ 0).
Detector check: finds the classic 2-piston fm (period 10, v = (−1,0,0), 1 zero-tick).
| box | slime | connected configs | fms found |
|---|---|---|---|
| 4×2×2 | ≤ 3 | 74.5 M | 0 |
| 3×3×2 | ≤ 3 | 138.0 M | 0 |
| 6×2×1 | ≤ 4 | 20.8 M | 0 |
Evidence only [H]: no 2-piston 1-source fm with ≤ 3 slime in these boxes.

All three boxes done (233 M connected configs, 0 fms). Not a proof: bigger boxes, more slime, honey, other
sources/blocks and starts with pending ticks or moving blocks are outside the search.
