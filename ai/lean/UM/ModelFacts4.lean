/-
  UM.ModelFacts4 : conservation of real blocks (round-3 fact 42 / "item 2").
  Real block = `View.real` (every non-air, non-head, non-moving block, plus the block carried by a live moving
  block entity). Reuses the accounting of the speed proof (`Acct`, `chainI`).
-/
import UM.Speed.Final
import UM.ModelFacts

namespace UM.Facts4
open UM UM.Speed

/-- the Inv'' instance of the per-tick accounting (as in `speed_bound`). -/
theorem stepI'' {s s' : St} (hw : WFI Inv'' s) (hs : StepNZT s s') :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 1 s s' ∧ WFI Inv'' s' ∧ Frame s s' :=
  tick_stepI Inv'' (fun _ h => h.toInv) (fun _ h => (inv''_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl))
    (fun _ h => (inv''_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)) frameSpec (invSpecJM_of mvPhases)
    handSpec p1Spec (p2SpecI'' mvEvent) p3Spec hw hs

theorem chainI'' (T : Nat) {s s' : St} (hw : WFI Inv'' s) (hr : ReachNZT T s s') :
    ∃ S P, S ≤ 12 * P ∧ Acct S P T s s' ∧ Frame s s' :=
  chainI Inv'' (fun _ h => h.toInv) (fun _ h => (inv''_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl))
    (fun _ h => (inv''_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)) frameSpec (invSpecJM_of mvPhases)
    handSpec p1Spec (p2SpecI'' mvEvent) p3Spec T hw hr

theorem wfi_reach : ∀ (T : Nat) {s s' : St}, WFI Inv'' s → ReachNZT T s s' → WFI Inv'' s' := by
  intro T; induction T with
  | zero => intro s s' hw h; have : s' = s := h; subst this; exact hw
  | succ k ih => intro s s' hw ⟨m, hs, hr⟩; obtain ⟨_, _, _, _, hwm, _⟩ := stepI'' hw hs; exact ih hwm hr

theorem reach_split : ∀ (a b : Nat) {s s' : St}, ReachNZT (a + b) s s' → ∃ m, ReachNZT a s m ∧ ReachNZT b m s' := by
  intro a; induction a with
  | zero => intro b s s' h; exact ⟨s, rfl, by simpa using h⟩
  | succ k ih =>
    intro b s s' h
    rw [show k + 1 + b = (k + b) + 1 by omega] at h
    obtain ⟨m, hs, hr⟩ := h
    obtain ⟨m', h1, h2⟩ := ih b hr
    exact ⟨m', ⟨m, hs, h1⟩, h2⟩

def u0 : Vec := ⟨0, 0, 0⟩
theorem u0_unit : u0.unit := ⟨by decide, by decide, by decide⟩

/-- C42a (G). No duplication: over any no-0-tick run from a valid state, the number of real blocks never
    increases (on any duplicate-free list covering the start and every written cell). -/
theorem c42_no_dup (T : Nat) {s s' : St} (hw : WFI Inv'' s) (hr : ReachNZT T s s') (L : List Pos)
    (hc : Cov L s s') : cnt L s'.view ≤ cnt L s.view := by
  obtain ⟨S, P, -, A, -⟩ := chainI'' T hw hr
  exact (A u0 L u0_unit hc).1

/-- C42b (G). Conservation along a flying machine: in a valid flying machine (the hypotheses of `speed_bound`),
    every state of the period run has exactly as many real blocks as the start state. -/
theorem c42_machine_const (s : St) (T : Nat) (v : Vec) (hv : ValidFMI Inv'' s T v) :
    ∃ s' L, ReachNZT T s s' ∧ Cov L s s' ∧ cnt L s'.view = cnt L s.view ∧
      ∀ k, k ≤ T → ∃ m, ReachNZT k s m ∧ ReachNZT (T - k) m s' ∧ cnt L m.view = cnt L s.view := by
  obtain ⟨hw, -, ⟨Ls, hLs⟩, -, s', hr, hobs⟩ := hv
  obtain ⟨-, -, -, -, f⟩ := chainI'' T hw hr
  obtain ⟨L, hc⟩ := cover_exists f Ls hLs
  have cr : ∀ p, s.view.real p = true → p ∈ L := fun p hp => hc.2.1 p (real_nonair _ _ hp)
  have cr' : ∀ p, s'.view.real p = true → p ∈ L := fun p hp => cov_succ f hc p (real_nonair _ _ hp)
  have hend : cnt L s'.view = cnt L s.view := (shift_stats (shv_of_obs hobs) u0 hc.1 cr cr').1
  refine ⟨s', L, hr, hc, hend, fun k hk => ?_⟩
  obtain ⟨m, h1, h2⟩ := reach_split k (T - k) (by rw [show k + (T - k) = T by omega]; exact hr)
  have hwm := wfi_reach k hw h1
  obtain ⟨-, -, -, -, f1⟩ := chainI'' k hw h1
  obtain ⟨-, -, -, -, f2⟩ := chainI'' (T - k) hwm h2
  obtain ⟨c1, c2⟩ := cov_split hc f1 f2
  have a1 := c42_no_dup k hw h1 L c1
  have a2 := c42_no_dup (T - k) hwm h2 L c2
  exact ⟨m, h1, h2, by omega⟩


open UM.Facts in
/-- headless extended piston (no head in front) with a sandstone block in front, given an update. -/
def wDel (k : Nat) : St := runW [(o, .piston false .east true), (P 1 0 0, .sandstone)] (bump F o) k

open UM.Facts in
/-- C42c (C). Deletion is possible: a headless extended piston that retracts runs `removeBlock(pos + dir)` and
    deletes the block in front of it, with no 0-tick (the mechanism of bedrock breaking in the game). The start is a
    plain world, valid for `speed_bound`. So "no deletion" fails in general; C42b shows it holds along flying
    machines. -/
theorem c42_deletion :
    at' (wDel 0) 1 0 0 = .sandstone ∧ at' (wDel 3) 1 0 0 = .air ∧ at' (wDel 3) 0 0 0 = .piston false .east false ∧
    zeroTicks (wDel 3) = 0 ∧ ok (wDel 3) := by decide +kernel

end UM.Facts4

#print axioms UM.Facts4.c42_no_dup
#print axioms UM.Facts4.c42_machine_const
#print axioms UM.Facts4.c42_deletion
