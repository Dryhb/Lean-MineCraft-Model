# IDEAS: beating Myren's 80/13 ≈ 6.1538 b/s (Java, push limit 12, no 0-tick block dropping)

Brainstorm only. Nothing here is proved unless it says "proved". Tags: [gain] [difficulty] [Lean].
Units: s = |v|_1 per game tick, b/s = 20 s. Myren: s ≤ 4/13.

## 0. Levers: how much does each kind of loss buy? (simple block-time arithmetic)
Myren's accounting: C·T ≥ 3S + 3P, S ≥ C·D, P ≥ S/12. Change one term and you get:
- δ = fraction of blocks that are NOT pistons (density bound, proved): 80(1-δ)/(13-12δ).
  Slope ≈ 0.47 b/s per unit of δ. **Weak lever**: δ = 1% buys 0.005 b/s.
- β = extra ticks a pusher is unavailable per push (it stays extended before retracting): 240/(39+β).
  β=1 → 6.000, β=2 → 5.854, β=3 → 5.714. **Medium lever**, but it only acts on the 1/13 that are pushers.
- ι = fraction of block-ticks idle (neither pushed nor pushing): (80/13)(1-ι). **Strong lever**: ι = 5% → 5.85.
- s̄ = average push size: 20 s̄ / (3(s̄+1)). s̄ = 11 → 6.11.
Conclusion: anything that only forces non-pistons (δ) gives tiny gains (0.001–0.01 b/s). Real gains need
forced idle time among the pushed 12/13, or forced extra busy time for pushers, or smaller pushes.

## 1. Engine facts used below (checked against sources_*.txt)
- F1 Resolver traces a forward line from every block it adds; hitting an immovable cell (extended piston,
  head, moving block) fails the whole push [Resolver 145-147]. A push can never contain the pusher's own cell.
- F2 triggerEvent re-checks power at event time; extend aborts if unpowered [PistonBaseBlock 149-151].
- F3 Retract (event 1/2) turns the base into MOVING_PISTON (immovable) for its 3-tick move [172-177].
  Extended bases are immovable. So a pusher is unavailable from extension t to retract-landing t'+2: t'-t+3 ticks.
- F4 Power: only observers and redstone blocks are sources; pistons, observers, redstone blocks, glass are NOT
  conductors; full-cube blocks (sandstone, note block, lamp, terracotta) are. A redstone block gives no direct
  power, so it powers only the ≤5+5 pistons next to it or QC-below it. An observer outputs to ONE cell; via a
  conductor there it reaches ≤5 neighbours + ≤5 QC pistons. So **K ≤ ~11 pistons per source per tick** (verify).
- F5 Moving blocks give no signal. A block pushed every 3 ticks is still a real block between landing
  (BE phase of tick τ+2) and its next push (block events of τ+3) — so "sources must be idle" is FALSE.

## 2. Ideas

### A. Power / timing
1. **Pusher extra busy time β (subclass theorems)**. A non-sticky piston has β=0 only if it loses power in
   the SAME block-event phase after extending (F3). That needs a block in its power path (source or
   conductor, all non-pistons, F4) to be pushed later in that phase. Otherwise β ≥ 1 ⇒ ≤ 6.000 b/s; if only
   observer pulses turn pistons off, β ≥ 2 ⇒ ≤ 5.854 b/s. [subclass gain large][easy][Lean: add an
   `extendedUntil` time per push to PistonTrace; proof = Myren with 3+β]. Strong candidate.
2. **Sticky pushers**. A sticky piston that pushed cannot retract for 2 ticks (fact) ⇒ β ≥ 2; and its pull
   goes the opposite way (push +f, pull −f), so one of its two actions is useless or harmful. "All pushers
   sticky" ⇒ ≤ 5.85, probably ≤ 5.71. [subclass][easy][Lean yes]. Check what "within 2 ticks" means exactly.
3. **Power-source density (first uniform strict bound)**. Every extension at tick t needs a stationary source
   within a bounded neighbourhood (F2, F4), each source serves ≤ K extensions per tick ⇒ P ≤ K·m·T
   (m = non-pistons) ⇒ m/C ≥ s/(12K). Combined with the density bound: for K = 11, s ≤ 0.30764/tick
   = **≈ 6.1528 b/s**. Tiny, but uniform and strictly below 80/13. [gain 0.001][moderate: needs a locality
   bridge lemma in the engine][Lean: abstract part is a few lines on top of density_bound].
4. **Depower coupling (1 + 3 as one LP)**. β=0 pushes need a non-piston power-path block moved in the same
   tick; each such move serves ≤ K pistons; non-pistons move ≤ once per 3 ticks. LP over (share of β=0 pushes, δ):
   about 1/143 non-pistons let every push have β=0 ⇒ the optimum stays ≈ 6.150. Same tiny gain, but it's
   the right setup to add more costs. [small][moderate][Lean: LP certificate, `linarith`].
5. **Observer pulse phase counting**. An observer fires 2 ticks after a change and stays on 2 ticks, and it stops
   sending signal while moving. In a periodic schedule this only shifts phases; it does not stop pistons
   being used every tick. **Likely false** as a source of gain unless combined with 1.

### B. Geometry of the line pushes (axis machine v = +x first; diagonal machines need extra care)
6. **Shadow lemma**. If pusher p pushes along f at tick t, the block a at p−f cannot be pushed along f during
   [t, t+2] (its forward line hits p, which is extended/moving, F1; if a goes first, p joins a's push and
   cannot push). A block that is always pushed along f is pushed once in any 3 ticks in a row ⇒ ≥ 1 idle tick
   for a. So every push either has air behind the pusher, or costs ≥ 1 idle tick (⇒ ≤ 6.0 for machines
   where no pusher has air behind it). [first-order on that subclass][easy-moderate][Lean: abstract with positions].
   Catch: "air behind the pusher" is natural (the start of the pusher's own last line push always has air
   behind it), so in general the cost moves to idea 7.
7. **Line-start support**. Every pushed line starts either right in front of the pusher or next to a
   slime/honey block in the same group (or at a slime block). After a push, the line's first block has air behind it
   (head retracted), and only the pusher can fill that cell (axis case). So that block's next push within
   3 ticks must start next to slime/honey. Consequence: sticky blocks ≥ ~(pushes)/(2·6) ⇒ δ ≥ ~1/156 ⇒ ≈ 6.151.
   Small on its own (δ lever), but it's the main combinatorial fact for C.
8. **Run law (synchronous view)**. In one row at one moment, the pushed blocks of a run (a maximal unbroken
   stretch of blocks) are a suffix ending at air, with at most one pusher. Blocks before that pusher are
   blocked (6). Pure rows with no slime: the rear block never moves; with only the pusher allowed to start lines:
   speed 1/6 per tick (3.33 b/s) by hand. Gives the rule "the loss in a row is paid for with slime".
   [diagnostic][easy][Lean: finite-state, decide].
9. **Group closure / phase colouring**. A slime block pulls along every pushable neighbour, so neighbouring groups with a
   sticky contact must be pushed in different ticks mod 3, or in queue order, or touch at a slime–honey face.
   It looks like 3-phase layered schedules satisfy this. **Likely false** as a gain on its own; useful as a constraint in 12/13.
10. **Front and rear faces**. Front-face blocks cannot be pushers (nothing ahead to push); rear-face blocks move
   only through slime. That costs O(C^{2/3}): **not uniform** (disappears for large C), but stacks with
   PowerBound for small C.
11. **Air budget**. Every line uses one air cell at its front and leaves one behind. Air does not count in C,
   so this costs nothing. **Likely false** as a gain.

### C. Global / structural
12. **Rigidity of the 13-clique optimum, then stability**. Equality in Myren forces: no idle time, every push exactly
   12, every block pushed every 3 ticks or pushing, all pushes along +u. Show this rigid structure is
   impossible in Z^3 (via 1+6+7), then make it quantitative ("ε-near optimal ⇒ ε-near rigid"). The strict
   part is easy; the quantitative part is the real work. [potentially first-order][hard][Lean partly].
13. **Potential function**. Φ = Σ_blocks u·pos − λ·(#pushers with air in front) − μ·(#blocks behind a busy
   pusher)…; look for weights where each tick raises Φ by ≤ c < 4/13 per block. That is the dual of the LP in 14,
   so search for it by computer, not by hand.

### D. Compute-heavy
14. **Local space-time LP (discharging / flag-algebra style)**. Variables = how often each local pattern
   (radius r in space × 3–6 ticks around a block) occurs, averaged over one period. Constraints = the patterns
   must agree on their overlaps, plus engine rules that only look at a small area (1, 3, 6, 7, 8 and the resolver at radius ≤ 12).
   Objective = speed. A dual solution is a finite rational certificate; Lean checks it by enumerating the patterns
   (`decide`/`native_decide` plus `linarith`). It works for every machine size because averaging over the period is exact.
   Start with 1 row × 6 ticks. [unknown, possibly first-order][hard][Lean yes].
15. **SAT/ILP search over abstract lattice machines**. A simplified engine (3 phases, rules F1–F4, push
   limit, busy rules) on a torus of size N^3 with period ≤ 12. Find the best speed for N ≤ 6–8: it tells you
   whether the abstract geometric optimum is really < 4/13 and which rule is the binding one. Not a proof
   (N is bounded), but it shows what to prove in 14. Infeasibility certificates (DRAT) for small boxes could be
   checked. [guidance][moderate][partial].
16. **Exact search for small C**. Enumerate abstract push traces and geometric placements for C ≤ ~16 to get
   exact optima (non-uniform, but sharper than PowerBound 4(C−1)/(13C−12)). [small][moderate][Lean via decide].
17. **One-row automaton**. Model a single row as a finite-state transducer (cell states × phase), with "slime
   support" as an input that has a cost. Max mean-payoff cycle (Karp) = exact row speed as a function of
   slime use. Feeds 7/8 with exact constants. [diagnostic→lemma][easy-moderate][Lean: check the cycle].
18. **Compactness ⇒ optimal infinite machine**. Doesn't give a bound by itself, but it justifies working with
   averages (14) and lets 12 be stated for an optimal infinite object.

## 3. Ideas flagged as likely FALSE or too weak
- "Sources must be idle when they emit": false at game-tick level (F5).
- 5, 9, 11 above: probably no gain on their own.
- 10: not uniform.
- Anything based only on δ: true but ≤ ~0.01 b/s (see §0).
- "Same-tick retraction is impossible": contradicts the known fact; it's only conditional (idea 1).

## 4. Top 3 (plausible gain × feasibility)
1. **β-accounting + same-tick-retraction characterisation (ideas 1, 2, 4).**
   Subclass bounds 6.0 / 5.85 right away. Gives the exact condition under which the full 80/13 is even possible.
   First step: add `retractTime ≥ time` to every pusher act in PistonTrace, with busy interval
   [time, retractTime+2]. Prove `|v|·(39+β)·C ≤ 12·T·…` by copying MyrenProof. Then write the engine
   statement "retract in the same tick ⇒ a power-path block moved later in that block-event phase" as a bridge lemma.
2. **Power-locality density ⇒ first uniform strict bound ≈ 6.1528 (idea 3).**
   First step: work out K exactly (enumerate the source → conductor → QC geometry from F4; script plus `decide`).
   Add `src : Fin C → Bool` and the axiom "every act at t has a non-moving source within the radius-3 neighbourhood"
   to PistonTrace. Prove m·12K·T ≥ C·D, then combine with `density_bound`. Pure arithmetic after that.
3. **Shadow lemma + row automaton → local LP (ideas 6, 7, 17, 14).**
   The only route here with a credible first-order gain. First step: a Python script for the 1-row model
   (states: block, pusher, busy, air × phase; costed "slime support" moves). Compute the best mean speed against slime
   cost. If the row LP is clearly < 4/13 at bounded slime cost, lift it to 3D using "each slime supports ≤ 6 starts" and
   write the dual as a Lean-checkable certificate.
