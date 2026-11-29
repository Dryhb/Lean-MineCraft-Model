# ideas_more: 4 remaining ideas, computed (calc.py here). Units: s = |v|1/tick, b/s = 20 s, pi = piston fraction,
# mu = 1-pi non-piston fraction, a = acts/tick/C.  Base inequality (density_bound): s(1+12pi) <= 4(pi - b), b = beta-time/tick/C.
# Myren = 80/13 = 6.1538.  idea 2 (done) = 6.1527 (K=11), from a <= K*mu.

## 1. Off-edge supply (UNIVERSAL; strengthens idea 2 by 3x in mu)   best uniform bound: 6.1505 b/s (K=11), 6.1502 (K=10)
Claim: between two extensions of one piston there is a retraction, i.e. the piston loses ALL power (checkIfExtend
[PistonBaseBlock 100-112] needs !extend && EXTENDED). Extended pistons are immovable (F3), so the power loss is an
off-edge of a non-piston: (a) X = redstone block/conductor/observer MOVES away (moving block emits 0, F5) or (b) an observer
pulse ends. Idea 2 counted extensions per tick (a <= K*mu, no 1/3). Off-edges: a block moves at most once per 3 ticks (busy),
an observer pulse-end at most once per 4 ticks (on at sigma+2, off sigma+4, retrigger only when !POWERED). One X-event
depowers <= K pistons (K=11 from enum.py/idea2; 10 for axis v since the facing-v... piston whose front is R is not powered).
So  #acts <= K*(T/3)*m + nP,  i.e. a <= (K/3) mu; with a >= s/12: mu >= s/(4K).  Insert in s(13-12mu) <= 4(1-mu):
 K=11: s <= 0.307526 = 6.1505 b/s;  K=10: 6.1502;  (idea 2: 6.1527/6.1526).  Gain over 80/13: 0.0033 b/s (K=11). Still tiny: it is a delta-lever.
Checks: sticky pulls need no extra count (retraction is the act); A1 caveat of idea 2 disappears for extensions, K->2K only if
pulls are also counted as acts: then 6.1522. The extension itself needs an ON-edge but that is free (a piston can LAND next to a static
R and extend), so only OFF-edges count -- this is why a/3 and not a.
Weak point: observers. Off-edge rate per observer: natural end >= 4 apart, move-end >= 3 apart, but a natural end can be
followed by a rise 2 ticks later and a same-tick push; computed schedules give <= 1/4 per tick, not proved. Safe fallback: <= 1/2
per tick per block, K=10..11: E=5.5 -> mu >= s/66: 6.1514.
Rigor: medium-high. Lean: add to PistonTrace `off : Act -> Fin C x Nat` (attributed source block, tick) with axioms (i) #acts with off=(b,t) <= K,
(ii) two off ticks of the same b differ by >= 3, (iii) isSrc b => not piston, (iv) acts <= #offs + nP. Pure counting (like flat_nodup/MyrenSource),
then quadratic via integer certificate: |v|(C+12n) <= 4nT, 4K*m*T >= C|v|*... , n+m <= C ==> 13|v|*... < 4T - c|v|^2; rational form:
s <= 0.3075 for K<=11 (0.3076 refuted, verified in calc.py). Needs bridge lemma "retraction => some power-path block changed this tick".

## 2. Same-tick retraction (beta=0) cost -- subsumed by 1, no new gain
beta=0 needs a power-path block X pushed LATER in the same block-event round. Order cost is nil: the last act of a tick can depower
itself by pushing its own power block in its own line (vertical piston: R at p+2up gives power via QC step 3 and sits in the pushed line;
horizontal: R held by a slime in the line). So no forced beta>=1 per tick. Cost = only that X-moves supply <= K off-edges each (= idea 1 above,
which already charges every act, not only beta=0 ones). Idea 4 of IDEAS (1/143) becomes mu >= s/44 = 1/143 for s=.3077: same number, but now for ALL acts.
Observer-driven acts have beta >= 2 (rise t, off t+2); mixing in the LP never helps (R-type is strictly better), so no forced beta>0. Observer-only
subclass: s(5/3+12pi) <= 4pi, mu>=s/30 -> 5.847 b/s (5.854 without density). Rigor of the subclass: high; universality: NO.

## 3. Sticky pull accounting (subclass bound 6.1149 b/s = 0.30574, rigorous; universal gain 0)
Engine facts (resolver 163-203, triggerEvent 163-208): (i) a retraction pull starts at pos+2dir with push direction -dir; the line ahead (pos+dir) is
air (head removed), so a pull moves EXACTLY ONE block unless the pulled block is slime/honey (back-chain + addBranchingBlocks). So m>=2 pulled blocks
=> a sticky root in the group; a slime root is busy 3 ticks => slime-rooted pulls <= (mu_slime)/3 per tick. (ii) event 2 (DROP, no pull): if the retraction is
queued while the cell pos+2dir is still an extending MOVING_PISTON (i.e. t' <= t+2 after a push, F5 landing), the sticky piston just retracts.
So push+pull in one cycle needs retract >= t+3, window >= 6 ticks for 2 acts, one of which moves blocks by -f (useless for axis v). A pull-only machine (all
forward displacement from retractions, extensions push nothing): LP  max s=12a1+a0, a1<=mu/3, 3a+3(1-mu)s<=1-mu: s=0.305744 at mu=0.0765 (=~1/13),
6.1149 b/s. Pushing machines avoid all of this => universal gain 0. Rigor high, Lean: split acts into push (extension) / pull (retraction) with
`pull a -> (pushed.length = 1 or exists sticky in pushed)` and `sticky => nonpiston`; add `slimeBusy`. Needs bridge lemma from resolver (finite, moderate).

## 4. Pusher power/geometry facts that I checked and found NOT forcing loss
- Head/immovable: extended base+head is immovable (F1,F3) but this is exactly the busy 3+beta already used; no new waste.
- Push-limit waste: the 12-line needs air only in FRONT; air is free (not in C). A 12-push needs no slime. No forced shortfall found.
- Observer re-arm (>=4 per rising edge) does not force idle ticks of pistons: one observer may serve K_O pistons per pulse; it only enters via 1 (E).
- Axis machines: pistons facing != +v are useless acts, so K_useful = 10 for axis v (R at the front of a piston cannot power it): numbers above for K=10.

## Summary table (b/s)   Myren 6.1538
 1 off-edge supply (universal) 6.1505 (K=11)  | 6.1502 (K=10) | 6.1514 (fallback E=5.5)
 2 beta=0 ordering: no extra | observer-only subclass 5.847
 3 sticky/pull-only subclass 6.1149
 BEST UNIVERSAL: 6.1505 b/s = 20*0.307526 (s <= 0.3075 rational). Everything universal is a delta lever; only subclass results are big.
