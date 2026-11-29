/-
  UM.Speed.Power : Myren-model `power_bound` and `strict_bound` on the engine model.
  NonPistonK (engine fact, open): a moving flying machine contains a non-piston real block
  (only observers and redstone blocks emit signal; without signal no piston extends).
-/
import UM.Speed.DefsK

namespace UM.Speed
open UM

def CovS (L : List Pos) (s : St) : Prop := L.Nodup ∧ ∀ p, s.world p ≠ .air → p ∈ L

/-- [engine fact] a moving machine is not made of pistons only. -/
def NonPistonK : Prop :=
  ∀ s T v, ValidFMI Inv'' s T v → v.norm1 ≠ 0 → ∀ L, CovS L s → cntK pistonT L s.view < cntK allT L s.view

/-- [power_bound] |v|₁ (13C - 12) ≤ 4 (C - 1) T. -/
def PowerBound : Prop :=
  ∀ s T v, ValidFMI Inv'' s T v → ∀ L, CovS L s →
    v.norm1 * (13 * cntK allT L s.view - 12) ≤ 4 * (cntK allT L s.view - 1) * T

/-- [strict_bound] every moving flying machine is strictly slower than 80/13 b/s. -/
def StrictBound : Prop := ∀ s T v, ValidFMI Inv'' s T v → v.norm1 ≠ 0 → 13 * v.norm1 < 4 * T

/-- arithmetic of power_bound: density with n ≤ C - 1. -/
theorem power_arith (X C n T : Nat) (hC : 0 < C) (hn : n + 1 ≤ C)
    (hD : X * (C + 12 * n) ≤ 4 * n * T) : X * (13 * C - 12) ≤ 4 * (C - 1) * T := by
  obtain ⟨m, rfl⟩ : ∃ m, C = m + 1 := ⟨C - 1, by omega⟩
  have e1 : 13 * (m + 1) - 12 = (m + 1) + 12 * m := by omega
  rw [e1, show m + 1 - 1 = m by omega]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul] at hD
    have hX : X = 0 := by
      rcases Nat.eq_zero_or_pos X with h | h
      · exact h
      · have := Nat.mul_pos h (Nat.succ_pos m)
        exact absurd (Nat.lt_of_lt_of_le this hD) (Nat.lt_irrefl 0)
    subst hX; simp
  · -- 3X ≤ T from 12 n X ≤ 4 n T
    have h12 : n * (12 * X) ≤ n * (4 * T) := by
      have : X * (m + 1) + n * (12 * X) ≤ n * (4 * T) := by
        have a : X * ((m + 1) + 12 * n) = X * (m + 1) + n * (12 * X) := by
          rw [Nat.mul_add]; congr 1; ac_rfl
        have b : 4 * n * T = n * (4 * T) := by ac_rfl
        rw [← a, ← b]; exact hD
      omega
    have h3 : 12 * X ≤ 4 * T := Nat.le_of_mul_le_mul_left h12 hpos
    -- X(m+1) + 12 n X ≤ 4 n T and 12 (m-n) X ≤ 4 (m-n) T
    obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    have hd : d * (12 * X) ≤ d * (4 * T) := Nat.mul_le_mul_left d h3
    have a : X * ((n + d + 1) + 12 * (n + d)) = X * ((n + d + 1) + 12 * n) + d * (12 * X) := by
      rw [Nat.mul_add 12 n d, ← Nat.add_assoc, Nat.mul_add X _ (12 * d)]
      congr 1; ac_rfl
    have b : 4 * (n + d) * T = 4 * n * T + d * (4 * T) := by
      rw [Nat.mul_add, Nat.add_mul]; congr 1; ac_rfl
    rw [a, b]; omega

theorem power_of (hD : DensityBound) (hN : NonPistonK) : PowerBound := by
  intro s T v hv L hL
  have hd := hD s T v hv L hL.1 hL.2
  by_cases hX : v.norm1 = 0
  · rw [hX]; simp
  · have hlt := hN s T v hv hX L hL
    exact power_arith v.norm1 (cntK allT L s.view) (cntK pistonT L s.view) T (by omega) hlt hd

/-- arithmetic of strict_bound. -/
theorem strict_arith (X C T : Nat) (hC : 0 < C) (hX : 0 < X)
    (hP : X * (13 * C - 12) ≤ 4 * (C - 1) * T) : 13 * X < 4 * T := by
  refine Nat.lt_of_not_le (fun h => ?_)
  have h1 : 13 * (X * (13 * C - 12)) ≤ 13 * (4 * (C - 1) * T) := Nat.mul_le_mul_left 13 hP
  have h2 : 13 * (4 * (C - 1) * T) ≤ (13 * X) * (13 * (C - 1)) := by
    have : 13 * (4 * (C - 1) * T) = (4 * T) * (13 * (C - 1)) := by
      ac_rfl
    rw [this]; exact Nat.mul_le_mul_right _ h
  have h3 : (13 * X) * (13 * C - 12) ≤ (13 * X) * (13 * (C - 1)) := by
    have := Nat.le_trans h1 h2; rwa [← Nat.mul_assoc] at this
  have := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

/-- needs one cover and C > 0, both from ValidFMI. -/
theorem strict_of (hP : PowerBound) : StrictBound := by
  intro s T v hv hX
  obtain ⟨_, _, ⟨Ls, hLs⟩, ⟨p0, hp0⟩, _⟩ := id hv
  obtain ⟨L, hn, hc⟩ : ∃ L : List Pos, L.Nodup ∧ ∀ p, s.world p ≠ .air → p ∈ L :=
    ⟨dd Ls, nodup_dd Ls, fun p hp => (mem_dd).2 (hLs p hp)⟩
  have hC : 0 < cntK allT L s.view := by
    unfold cntK
    refine List.length_pos_of_mem (List.mem_filter.2 ⟨hc p0 (real_nonair _ _ hp0), ?_⟩)
    simp [View.realK, hp0, allT]
  exact strict_arith _ _ _ hC (Nat.pos_of_ne_zero hX) (hP s T v hv L ⟨hn, hc⟩)

theorem strict_bound_of (hD : DensityBound) (hN : NonPistonK) : StrictBound := strict_of (power_of hD hN)

end UM.Speed
#print axioms UM.Speed.strict_bound_of
