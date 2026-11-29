# Plan: speed bound for flying machines without 0-tick (Lean target `UM.SpeedBoundNZT`)

Goal: `FlyingMachineNZT s T v → 13·|v|₁ ≤ 4·T` (≤ 12/13·20/3 b/s). Arithmetic core: `UM.MyrenTick.bound` (proved).
Abstract block-identity version of Myren's proof: `UM.Myren.MyrenBound` (proof in progress, UM/MyrenProof.lean).

## Notions (on states, so the periodic end state can replace the missing "next period")
- real block of a cell: the block itself, or for a moving cell the BE's moved state; real = not air, not piston head.
- C(s) = number of real blocks; Φ_u(s) = Σ_real u·p for a sign vector u with u·v = |v|₁.
- engaged in snapshot s: real cells that are moving or extended pistons. E(s) = their number.
- events of tick t: pushed source cells + the pushing piston of every successful moveBlocks(extending or pulling).
- marker: a moving cell whose BE has progress = 1 (= created in the last tick).

## Bridge lemmas (each a separate task, all over StepNZT ticks s_{t-1} → s_t, t = 1..T)
B1 conservation: C(s_t) ≤ C(s_{t-1}) (no write creates a real block from nothing). With C(s_T) = C(s_0)
   (Obs equality + shift) ⇒ C constant = C over the period.
B2 displacement: Φ_u(s_t) − Φ_u(s_{t-1}) ≤ (blocks pushed in tick t)  ⇒ with Φ_u(s_T) = Φ_u(s_0) + C·|v|₁: C·D ≤ S.
B3 push limit: every moveBlocks has ≤ 12 pushed blocks (resolver: toPush.length ≤ 12) ⇒ S ≤ 12·P.
B4 per-tick budget: E(s_{t-1}) + events_t ≤ C (engaged at the start of tick t and blocks pushed/pushing in t are
   distinct real blocks of s_{t-1}: moving and extended cells are unpushable and cannot extend).
B5 units (needs NZT): every block pushed at tick τ is a moving cell in s_τ and s_{τ+1}; every pusher is an
   extended piston or moving in s_τ and s_{τ+1} (no 0-tick ⇒ BEs live exactly 3 ticks). The ones of s_{T+1}
   are carried by markers in s_T, equal in number to the markers of s_0 (Obs equality), which are exactly
   the carry-in engaged cells of s_1 ⇒ 2·(S+P) ≤ Σ_{t=1..T} E(s_t) = Σ_{t=0..T-1} E(s_t).
B6 nonempty ⇒ C > 0 (a finite non-empty periodic state with v ≠ 0 has a real block; v = 0 is trivial).
Then `MyrenTick.bound` gives the theorem. Infrastructure first: provenance lemmas over the ghost log
(every write's site), in the style of the old project (lessons in NEW_PROJECT_GUIDE.md).

## Framework for B1/B2/B4/B5 (design)
- Ghost: add `Change.push (pusher : Pos) (dir : Dir) (moved : List Pos)` logged by moveBlocks on success.
- `Pres R m := ∀ s, R s (m.run s).2` for a reflexive-transitive two-state relation R; one mutual theorem
  by induction on fuel proves `Pres R` for every engine function; primitives checked once.
- B1/B2 relation: R s s' := C(s') ≤ C(s) ∧ Φ(s') ≤ Φ(s) + (pushed-block count logged between s and s').
  Real-ness of a moving cell uses the BE stored at it, so R must also track the BE map (write + setBlockEntity
  are adjacent in moveBlocks/triggerEvent: treat the pair as one step).
- Power source (for the improved bound): a periodic machine with v ≠ 0 must log a push; every push needs
  pistonSignal true at event time, which needs an observer or redstone block (only signal sources) ⇒ ≥1
  non-piston real block ⇒ `UM.PowerBound` applies.

## 0-tick-including version
`UM.SpeedBound0`: same inequality for all flying machines. Open; B5 fails (finalTick placements). Later.
