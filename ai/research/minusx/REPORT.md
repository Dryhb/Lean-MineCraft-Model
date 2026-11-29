# minusx: do -x sticky pullers beat 18/59? (all moves +x, no 0-tick, power = redstone blocks only) — condensed
Code: lp_pull.py (LP variants), cert_check.py (exact sympy check). s = blocks/tick.
## Answer: NO — 18/59 (6.1017 b/s) still holds with pullers, thanks to one pull rule + redstone-only power.
## Puller model (sticky, faces -x, at p)
- Extend at t: head cell p-x must be air, nothing moves. Pull = retraction at t' >= t (always CONTRACT under no-0-tick);
  t' = t legal (head BE is a source BE -> AIR, not a 0-tick placement). Busy from t to t'+2: >= 3 ticks, like a pusher.
- Pulled set: start B at p-2x must be static; if B not slime/honey -> exactly 1 block; >= 2 blocks need a sticky B.
- Cutter offsets: the 9 non-back ones = those of a +x pusher (row lemmas apply); extra back-face offset (X's own row) is
  realizable (redstone block at p+x moved +x by another puller or slime).
## LP (lp_pull.py)
- busy c = 3, no stickiness rule: 40/131 (6.1069); break-even busy c = 10/3 (c >= 4 alone gives 18/59).
- Sticky-start pulls per sticky block per tick r: 1/3 -> 6.1029, 0.30 -> 6.1025, 1/6 -> 6.1017 = 18/59 (break-even 15/59).
- Gap lemma gives r <= 1/6: pulls from sticky B must come from its fixed row-successor at gap 1; restoring the gap needs a
  solo move (>= t'+3) and the next act is >= 3 later => pulls from B are >= 6 ticks apart.
- If sticky blocks could cut power (observers / non-redstone power): back to 40/131; no schedule above 18/59 found.
## Certificate (totals over N ticks, m = moves per block)
T: 3nP m + 3A <= nP N | Cp: A - o + 9M_R m <= 3M_R N | O2: o <= a2s + a2n | S: a2s <= M_S N/6
P: C m <= 12a1 + 12a2s + a2n | Fo: 3m <= N | Fs: 54m <= 17N (Myren side lemma).
Integer multipliers (x5) 18, 6, 6, 6, 5, 18, 1 => 59Cm - 18CN + 49 a2n <= 0 => 59 v <= 18 T. Own-row lemma not needed.
## Lean sketch (on GeomTrace / passBoundA)
Acts get `pull`, `start`; pull start at pusher-2ex, cell pusher-ex empty, pushed.length >= 2 -> sticky start; F2 offsets N0
plus +ex only for pulls; cutter isRedstone; sticky -> not redstone. Reuse pass_of_rows on non-back offsets
(nActs - nBack + 9 snpR <= 3 M_R N + K), nBack <= nPulls, gap lemma (per sticky b, pulls <= N/6 + 1), piston density
lemma (pulls included), then the linear combination and the K-period limit.
## Layer-C facts needed / risks
Pull resolver = 1 block for non-sticky start; t'=t gives no zero-tick log; moving start => empty pull; redstone block
getDirectSignal = 0 (no conductor relay, N0 exact). Gap-lemma spacing and "head cell holds no block" need engine proofs.
Unused constraints that may lower bounds further: power-gain timing, forced powering by static redstone blocks.
