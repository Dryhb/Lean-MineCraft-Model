import UM.MyrenDensityProof
import UM.PassBound

/-! Proof of `UM.Myren.PassBoundA`. -/

namespace UM.Myren

theorem pb_len {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun b => !p b)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true <;> simp [List.filter_cons, h] <;> omega

theorem pb_act (Q : PistonTrace) (a : Act Q.C) (h : a ∈ Q.acts) :
    a.pushed.length ≤ SpA Q a + (a.pushed.filter (fun b => !Q.isPiston b)).length := by
  have hnd := (Q.limit a h).2.1
  have e : SpA Q a = (a.pushed.filter Q.isPiston).length := by
    unfold SpA PL
    rw [List.countP_filter]
    have := count_filter_eq Q.C (fun b => Q.isPiston b && a.pushed.contains b)
      (a.pushed.filter Q.isPiston) (List.Pairwise.filter _ hnd) (by intro b; simp [and_comm])
    simpa [Bool.and_comm] using this
  have := pb_len a.pushed Q.isPiston
  omega

theorem pb_sum (Q : PistonTrace) (N : Nat) :
    ((Apref Q.toPushTrace N).map (fun a => a.pushed.length)).sum
      ≤ ((Apref Q.toPushTrace N).map (SpA Q)).sum + Q.snp N := by
  unfold PistonTrace.snp
  have h : ∀ a ∈ Apref Q.toPushTrace N, a.pushed.length ≤
      SpA Q a + (a.pushed.filter (fun b => !Q.isPiston b)).length :=
    fun a ha => pb_act Q a (List.mem_filter.1 ha).1
  have := sum_map_le' _ _ _ h
  rw [sum_map_add'] at this
  exact this

theorem pb_fin (c n y k T P Sp Snp S nA κ : Nat) (h1 : c * y ≤ S) (h2 : S ≤ 12 * P)
    (hS : S ≤ Sp + Snp) (hd : 3 * (P + Sp) ≤ n * (k * T + 2))
    (hp : nA + 9 * Snp ≤ 3 * (c - n) * (k * T) + κ) (hP : P = nA) (hn : n ≤ c) :
    118 * (c * y) ≤ 36 * (c * (k * T)) + 12 * (6 * n + κ) := by
  have e : 3 * (c - n) * (k * T) + 3 * n * (k * T) = 3 * c * (k * T) := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : n * (k * T + 2) = n * (k * T) + 2 * n := by rw [Nat.mul_add]; omega
  have e3 : 3 * n * (k * T) = 3 * (n * (k * T)) := by ac_rfl
  have e4 : 3 * c * (k * T) = 3 * (c * (k * T)) := by ac_rfl
  have e5 : 3 * (c - n) * (k * T) = 3 * ((c - n) * (k * T)) := by ac_rfl
  omega

theorem pb_limit (a b : Nat) (h : ∀ k : Nat, 118 * (k * a) ≤ 36 * (k * b) + K0) : 118 * a ≤ 36 * b := by
  by_cases hY : 118 * a ≤ 36 * b
  · exact hY
  · exfalso
    have h1 := h (K0 + 1)
    have : 36 * b + 1 ≤ 118 * a := by omega
    have h2 : (K0 + 1) * (36 * b + 1) ≤ (K0 + 1) * (118 * a) := Nat.mul_le_mul_left _ this
    have e1 : (K0 + 1) * (118 * a) = 118 * ((K0 + 1) * a) := by ac_rfl
    have e2 : (K0 + 1) * (36 * b) = 36 * ((K0 + 1) * b) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

theorem passBoundA : UM.Myren.PassBoundA := by
  intro F T v c n κ hc hF
  have hk : ∀ k : Nat, 118 * (k * (c * v.norm1)) ≤ 36 * (k * (c * T)) + 12 * (6 * n + κ) := by
    intro k
    obtain ⟨hC, hn, hκ, hper⟩ := hF k
    have hper := hper k (Nat.le_refl _)
    have hpass := (F k).pass (k * T)
    rw [hκ, hC, hn] at hpass
    have hnc : n ≤ c := by
      have := (F k).toPistonTrace.nP
      rw [← hn, ← hC]
      unfold PistonTrace.nP
      have := List.length_filter_le (F k).isPiston (List.finRange (F k).C)
      simpa using this
    have hd := dens_A (F k).toPistonTrace (k * T)
    rw [hn] at hd
    have hS := dens_all (F k).toPistonTrace (k * T)
    have hS12 := dens_S12 (F k).toPistonTrace (k * T)
    have hsum := pb_sum (F k).toPistonTrace (k * T)
    have e1 : (((F k).toPushTrace.total (k * T)).sub ((F k).toPushTrace.total 0)).norm1
        = ((F k).C * k) * v.norm1 := by
      rw [hper, norm_smul_part]
      have : ((((F k).C : Int) * (k : Int)).natAbs) = (F k).C * k := by omega
      rw [this]
    rw [e1] at hS
    have hnA : (F k).toPistonTrace.nActs (k * T) = (Apref (F k).toPistonTrace.toPushTrace (k * T)).length := rfl
    have hP := pb_fin c n (k * v.norm1) k T
      (Apref (F k).toPistonTrace.toPushTrace (k * T)).length
      (((Apref (F k).toPistonTrace.toPushTrace (k * T)).map (SpA (F k).toPistonTrace)).sum)
      ((F k).toPistonTrace.snp (k * T))
      (((Apref (F k).toPistonTrace.toPushTrace (k * T)).map (fun a => a.pushed.length)).sum)
      _ κ
      (by
        have : c * (k * v.norm1) = c * k * v.norm1 := by ac_rfl
        rw [← hC] at *; omega)
      (by omega) hsum hd (by rw [← hnA]; exact hpass) hnA hnc
    have a1 : k * (c * v.norm1) = c * (k * v.norm1) := by ac_rfl
    have a2 : k * (c * T) = c * (k * T) := by ac_rfl
    rw [a1, a2]; exact hP
  have := pb_limit (K0 := 12 * (6 * n + κ)) (c * v.norm1) (c * T) hk
  have a3 : c * (59 * v.norm1) * 2 = 118 * (c * v.norm1) := by ac_rfl
  have a4 : c * (18 * T) * 2 = 36 * (c * T) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left (by omega : c * (59 * v.norm1) ≤ c * (18 * T)) hc

end UM.Myren
