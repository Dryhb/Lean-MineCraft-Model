/- UM.Speed.Strict3J : density (proved) ⇒ power/strict bounds for Inv3', modulo the non-piston fact. -/
import UM.Speed.DensK3J
import UM.Speed.Power

namespace UM.Speed
open UM

/-- [open engine fact] a moving valid flying machine contains a non-piston real block. -/
def NonPistonK3' : Prop :=
  ∀ s T v, ValidFMI Inv3' s T v → v.norm1 ≠ 0 → ∀ L, CovS L s → cntK pistonT L s.view < cntK allT L s.view

def PowerBound3' : Prop :=
  ∀ s T v, ValidFMI Inv3' s T v → ∀ L, CovS L s →
    v.norm1 * (13 * cntK allT L s.view - 12) ≤ 4 * (cntK allT L s.view - 1) * T

def StrictBound3' : Prop := ∀ s T v, ValidFMI Inv3' s T v → v.norm1 ≠ 0 → 13 * v.norm1 < 4 * T

theorem powerBound3'_of (hN : NonPistonK3') : PowerBound3' := by
  intro s T v hv L hL
  by_cases hX : v.norm1 = 0
  · rw [hX]; simp
  · exact power_arith v.norm1 _ _ T (by have := hN s T v hv hX L hL; omega) (hN s T v hv hX L hL)
      (densityBound3' s T v hv L hL.1 hL.2)

theorem strictBound3'_of (hN : NonPistonK3') : StrictBound3' := by
  intro s T v hv hX
  obtain ⟨_, _, ⟨Ls, hLs⟩, ⟨p0, hp0⟩, _⟩ := id hv
  obtain ⟨L, hn, hc⟩ : ∃ L : List Pos, L.Nodup ∧ ∀ p, s.world p ≠ .air → p ∈ L :=
    ⟨dd Ls, nodup_dd Ls, fun p hp => (mem_dd).2 (hLs p hp)⟩
  have hC : 0 < cntK allT L s.view := by
    unfold cntK
    refine List.length_pos_of_mem (List.mem_filter.2 ⟨hc p0 (real_nonair _ _ hp0), ?_⟩)
    simp [View.realK, hp0, allT]
  exact strict_arith _ _ _ hC (Nat.pos_of_ne_zero hX) (powerBound3'_of hN s T v hv L ⟨hn, hc⟩)

/-- POWER BOUND (Myren-model `power_bound`, same hypothesis "at least one non-piston block"):
    |v|₁ (13C - 12) ≤ 4 (C - 1) T. -/
def PowerBoundNP : Prop :=
  ∀ s T v, ValidFMI Inv3' s T v → ∀ L, CovS L s → cntK pistonT L s.view < cntK allT L s.view →
    v.norm1 * (13 * cntK allT L s.view - 12) ≤ 4 * (cntK allT L s.view - 1) * T

theorem powerBoundNP : PowerBoundNP := fun s T v hv L hL hlt =>
  power_arith v.norm1 _ _ T (by omega) hlt (densityBound3' s T v hv L hL.1 hL.2)

end UM.Speed
#print axioms UM.Speed.powerBoundNP
#print axioms UM.Speed.densityBound3'
#print axioms UM.Speed.strictBound3'_of
