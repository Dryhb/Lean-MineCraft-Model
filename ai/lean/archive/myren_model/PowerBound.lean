import UM.MyrenDensityProof

namespace UM.Myren

/-- Family version (K-th trace periodic up to K periods). With at least one non-piston block (`n + 1 ≤ C`): speed ≤ 4(C-1)/(13C-12) blocks/tick. -/
theorem power_bound (F : Nat → PistonTrace) (T : Nat) (v : V3) (C n : Nat) (hC : 0 < C)
    (hF : ∀ K, (F K).C = C ∧ (F K).nP = n ∧ (F K).toPushTrace.PeriodicUpTo K T v ∧ (F K).PeriodicPUpTo K T v)
    (hn : n + 1 ≤ C) :
    v.norm1 * (13 * C - 12) ≤ 4 * (C - 1) * T := by
  have hd := density_bound F T v C n hC hF
  obtain ⟨m, hm⟩ : ∃ m, C = m + 1 := ⟨C - 1, by omega⟩
  have hnm : n ≤ m := by omega
  have e1 : 13 * C - 12 = C + 12 * m := by omega
  have e2 : C - 1 = m := by omega
  rw [e1, e2]
  generalize v.norm1 = X at *
  clear hm hF hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have : X = 0 := by
      have : X * C ≤ 0 := by simpa using hd
      rcases Nat.eq_zero_or_pos X with h | h
      · exact h
      · exact absurd (Nat.mul_pos h hC) (by omega)
    subst this; simp
  · apply Nat.le_of_mul_le_mul_left _ hpos
    have h1 : X * (C + 12 * m) * n ≤ X * (C + 12 * n) * m := by
      have h2 : X * C * n ≤ X * C * m := Nat.mul_le_mul_left _ hnm
      calc X * (C + 12 * m) * n = X * C * n + 12 * X * m * n := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ X * C * m + 12 * X * m * n := by omega
        _ = X * (C + 12 * n) * m := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    calc n * (X * (C + 12 * m)) = X * (C + 12 * m) * n := by rw [Nat.mul_comm]
      _ ≤ X * (C + 12 * n) * m := h1
      _ ≤ 4 * n * T * m := Nat.mul_le_mul_right _ hd
      _ = n * (4 * m * T) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
