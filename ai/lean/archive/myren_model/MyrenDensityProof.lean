import UM.MyrenProof
import UM.MyrenDensity

/-! Proof of `UM.Myren.DensityBound`, reusing the lemmas of `UM.MyrenProof`. -/

namespace UM.Myren

theorem double_count_L {C : Nat} (q : Act C → Fin C → Bool) (l : List (Fin C)) :
    ∀ A : List (Act C),
    (l.map (fun b => (A.filter (fun a => q a b)).length)).sum
      = (A.map (fun a => l.countP (q a))).sum := by
  intro A
  induction A with
  | nil =>
    have := sum_map_const' l 0
    simpa using this
  | cons a A ih =>
    have e : ∀ b, ((a :: A).filter (fun a' => q a' b)).length
        = (if q a b = true then 1 else 0) + (A.filter (fun a' => q a' b)).length := by
      intro b
      simp only [List.filter_cons]
      by_cases hq : q a b = true <;> simp [hq] <;> trace_state <;> omega
    simp only [e]
    rw [sum_map_add', sum_ite_eq, ih]
    simp only [List.map_cons, List.sum_cons]

theorem countP_inv {C : Nat} (a : Act C) (hnp : a.pusher ∉ a.pushed) (l : List (Fin C)) :
    l.countP (fun b => a.involves b)
      = l.countP (fun b => a.pusher == b) + l.countP (fun b => a.pushed.contains b) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.countP_cons, Act.involves] at ih ⊢
    have hx : ¬ ((a.pusher == b) = true ∧ a.pushed.contains b = true) := by
      rintro ⟨h1, h2⟩
      have : a.pusher = b := by simpa using h1
      subst this
      simp at h2
      exact hnp h2
    cases h1 : (a.pusher == b) <;> cases h2 : a.pushed.contains b
    · simp [h1, h2] at ih ⊢; omega
    · simp [h1, h2] at ih ⊢; omega
    · simp [h1, h2] at ih ⊢; omega
    · exact absurd ⟨h1, h2⟩ hx

abbrev PL (Q : PistonTrace) : List (Fin Q.C) := (List.finRange Q.C).filter Q.isPiston

abbrev SpA (Q : PistonTrace) (a : Act Q.C) : Nat := (PL Q).countP (fun b => a.pushed.contains b)

theorem dens_A (Q : PistonTrace) (N : Nat) :
    3 * ((Apref Q.toPushTrace N).length + ((Apref Q.toPushTrace N).map (SpA Q)).sum)
      ≤ Q.nP * (N + 2) := by
  have hnd : (PL Q).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have hbs : ((PL Q).map (fun b => 3 * ((Apref Q.toPushTrace N).filter (fun a => a.involves b)).length)).sum
      ≤ (PL Q).length * (N + 2) :=
    sum_map_le_const (PL Q) _ (N + 2) (fun b _ => busy_bound Q.toPushTrace N b)
  rw [sum_map_mul', double_count_L] at hbs
  have h2 : ((Apref Q.toPushTrace N).map (fun a => 1 + SpA Q a)).sum
      ≤ ((Apref Q.toPushTrace N).map (fun a => (PL Q).countP a.involves)).sum := by
    apply sum_map_le'
    intro a ha
    have hm := List.mem_filter.1 ha
    have hnp := (Q.limit a hm.1).2.2
    have hpp := Q.pusherPiston a hm.1
    rw [countP_inv a hnp]
    have : 0 < (PL Q).countP (fun b => a.pusher == b) := by
      rw [List.countP_pos_iff]
      exact ⟨a.pusher, by simp [PL, hpp], by simp⟩
    simp only [SpA]; omega
  rw [sum_map_add', sum_map_const'] at h2
  have : Q.nP = (PL Q).length := rfl
  rw [this]
  simp only [Nat.mul_one] at h2
  omega

theorem dens_disp (Q : PistonTrace) (N : Nat) :
    ((Q.ptotal N).sub (Q.ptotal 0)).norm1 ≤ ((Apref Q.toPushTrace N).map (SpA Q)).sum := by
  have h1 := vsum_norm (fun b => Q.pos b N) (fun b => Q.pos b 0) (PL Q)
  have h2 : ((PL Q).map (fun b => ((Q.pos b N).sub (Q.pos b 0)).norm1)).sum
      ≤ ((PL Q).map (fun b => ((Apref Q.toPushTrace N).filter (fun a => a.pushed.contains b)).length)).sum :=
    sum_map_le' _ _ _ (fun b _ => move_total Q.toPushTrace b N)
  rw [double_count_L] at h2
  exact Nat.le_trans h1 h2

theorem dens_all (Q : PistonTrace) (N : Nat) :
    ((Q.toPushTrace.total N).sub (Q.toPushTrace.total 0)).norm1
      ≤ ((Apref Q.toPushTrace N).map (fun a => a.pushed.length)).sum := by
  have hlim : ∀ a ∈ (Apref Q.toPushTrace N), a.pushed.length ≤ 12 ∧ a.pushed.Nodup ∧ a.pusher ∉ a.pushed :=
    fun a ha => Q.limit a (List.mem_filter.1 ha).1
  have dc2 := double_count (fun a b => a.pushed.contains b) (fun a => a.pushed.length)
      (Apref Q.toPushTrace N) (by
    intro a ha
    obtain ⟨_, hnd, _⟩ := hlim a ha
    exact count_filter_eq Q.C (fun b => a.pushed.contains b) a.pushed hnd (by intro b; simp))
  have h1 := vsum_norm (fun b => Q.pos b N) (fun b => Q.pos b 0) (List.finRange Q.C)
  have hmv : ((List.finRange Q.C).map (fun b => ((Q.pos b N).sub (Q.pos b 0)).norm1)).sum
      ≤ ((List.finRange Q.C).map (fun b =>
        ((Apref Q.toPushTrace N).filter (fun a => a.pushed.contains b)).length)).sum :=
    sum_map_le' _ _ _ (fun b _ => move_total Q.toPushTrace b N)
  rw [dc2] at hmv
  exact Nat.le_trans h1 hmv

theorem dens_S12 (Q : PistonTrace) (N : Nat) :
    ((Apref Q.toPushTrace N).map (fun a => a.pushed.length)).sum ≤ (Apref Q.toPushTrace N).length * 12 :=
  sum_map_le_const _ _ 12 (fun a ha => (Q.limit a (List.mem_filter.1 ha).1).1)

theorem dens_fin (c n y k T P Sp : Nat) (h1 : c * y ≤ 12 * P) (h2 : n * y ≤ Sp)
    (h3 : 3 * (P + Sp) ≤ n * (k * T + 2)) : y * (c + 12 * n) ≤ 4 * (n * (k * T + 2)) := by
  have e : y * (c + 12 * n) = c * y + 12 * (n * y) := by
    rw [Nat.mul_add]
    have : y * (12 * n) = 12 * (n * y) := by ac_rfl
    rw [this, Nat.mul_comm y c]
  omega

theorem dens_limit (n T Y : Nat) (h : ∀ k : Nat, k * Y ≤ 4 * (n * (k * T + 2))) : Y ≤ 4 * n * T := by
  by_cases hY : Y ≤ 4 * n * T
  · exact hY
  · exfalso
    have h1 := h (8 * n + 1)
    have h2 : (8 * n + 1) * (4 * n * T + 1) ≤ (8 * n + 1) * Y :=
      Nat.mul_le_mul_left _ (by omega)
    have e1 : (8 * n + 1) * (4 * n * T + 1) = 32 * (n * (n * T)) + 4 * (n * T) + 8 * n + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul]
      have : 8 * (n * (4 * (n * T))) = 32 * (n * (n * T)) := by
        simp only [← Nat.mul_assoc]; ac_rfl
      omega
    have e2 : 4 * (n * ((8 * n + 1) * T + 2)) = 32 * (n * (n * T)) + 4 * (n * T) + 8 * n := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul]
      have : 4 * (n * (8 * (n * T))) = 32 * (n * (n * T)) := by
        simp only [← Nat.mul_assoc]; ac_rfl
      omega
    omega

theorem density_bound : UM.Myren.DensityBound := by
  intro F T v c n _ hF
  have hk : ∀ k : Nat, k * (v.norm1 * (c + 12 * n)) ≤ 4 * (n * (k * T + 2)) := by
    intro k
    obtain ⟨hc, hn, hper, hperP⟩ := hF k
    have hper := hper k (Nat.le_refl _)
    have hperP := hperP k (Nat.le_refl _)
    rw [← hc, ← hn]
    generalize F k = Q at *
    have hA := dens_A Q (k * T)
    have hP := dens_disp Q (k * T)
    have hS := dens_all Q (k * T)
    have hS12 := dens_S12 Q (k * T)
    have e1 : ((Q.toPushTrace.total (k * T)).sub (Q.toPushTrace.total 0)).norm1
        = (Q.C * k) * v.norm1 := by
      rw [hper, norm_smul_part]
      have : (((Q.C : Int) * (k : Int)).natAbs) = Q.C * k := by omega
      rw [this]
    have e2 : ((Q.ptotal (k * T)).sub (Q.ptotal 0)).norm1 = (Q.nP * k) * v.norm1 := by
      rw [hperP, norm_smul_part]
      have : (((Q.nP : Int) * (k : Int)).natAbs) = Q.nP * k := by omega
      rw [this]
    rw [e1] at hS
    rw [e2] at hP
    have := dens_fin Q.C Q.nP (k * v.norm1) k T _ _
      (by
        have : Q.C * (k * v.norm1) = Q.C * k * v.norm1 := by ac_rfl
        omega)
      (by
        have : Q.nP * (k * v.norm1) = Q.nP * k * v.norm1 := by ac_rfl
        omega)
      hA
    have e : k * (v.norm1 * (Q.C + 12 * Q.nP)) = k * v.norm1 * (Q.C + 12 * Q.nP) := by ac_rfl
    rw [e]
    exact this
  exact dens_limit n T _ hk

end UM.Myren
