import UM.MyrenProof

/-! Generalisation of Myren's bound: the pusher of action `a` is busy `3 + β a` ticks (β = 0 is Myren). -/

namespace UM.Myren

structure BetaTrace extends PushTrace where
  β : Act C → Nat
  βmax : Nat
  βle : ∀ a ∈ acts, β a ≤ βmax
  pusherBusy : ∀ (i j : Fin acts.length) (b : Fin C), i ≠ j →
    acts[i].pusher = b → acts[j].involves b = true →
    acts[i].time + 3 + β acts[i] ≤ acts[j].time ∨ acts[j].time + 3 ≤ acts[i].time

/-- Occupation length of block `b` in action `a`. -/
def wt {C : Nat} (β : Act C → Nat) (b : Fin C) (a : Act C) : Nat :=
  (3 + β a) * (if a.pusher = b then 1 else 0) + 3 * (if a.pushed.contains b = true then 1 else 0)

theorem flat_nodup {C : Nat} (w : Act C → Nat) : ∀ A : List (Act C),
    A.Pairwise (fun a a' => w a = 0 ∨ w a' = 0 ∨ a.time + w a ≤ a'.time ∨ a'.time + w a' ≤ a.time) →
    (A.flatMap (fun a => (List.range (w a)).map (fun i => a.time + i))).Nodup := by
  intro A
  induction A with
  | nil => intro _; simp
  | cons a A ih =>
    intro h
    rw [List.pairwise_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih h.2, ?_⟩
    · exact List.pairwise_map.2 (List.nodup_range.imp (fun h e => h (by omega)))
    · intro x hx y hy e
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a', ha', hy'⟩ := List.mem_flatMap.1 hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy'
      have := h.1 a' ha'
      have := List.mem_range.1 hi
      have := List.mem_range.1 hj
      omega

theorem sum_swap {α β' : Type} (l : List β') (f : α → β' → Nat) : ∀ A : List α,
    (l.map (fun b => (A.map (fun a => f a b)).sum)).sum
      = (A.map (fun a => (l.map (fun b => f a b)).sum)).sum := by
  intro A
  induction A with
  | nil => simp [sum_map_const']
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add', ih]

theorem wt_pairwise (P : BetaTrace) (b : Fin P.C) :
    P.acts.Pairwise (fun a a' => wt P.β b a = 0 ∨ wt P.β b a' = 0 ∨
      a.time + wt P.β b a ≤ a'.time ∨ a'.time + wt P.β b a' ≤ a.time) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hne : (⟨i, hi⟩ : Fin P.acts.length) ≠ ⟨j, hj⟩ := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hne' : (⟨j, hj⟩ : Fin P.acts.length) ≠ ⟨i, hi⟩ := fun e => hne e.symm
  have li := P.limit _ (List.getElem_mem hi)
  have lj := P.limit _ (List.getElem_mem hj)
  have h1 := P.busy ⟨i, hi⟩ ⟨j, hj⟩ b hne
  have h2 := P.pusherBusy ⟨i, hi⟩ ⟨j, hj⟩ b hne
  have h3 := P.pusherBusy ⟨j, hj⟩ ⟨i, hi⟩ b hne'
  simp only at h1 h2 h3
  generalize P.acts[i] = a at *
  generalize P.acts[j] = a' at *
  obtain ⟨_, _, li3⟩ := li
  obtain ⟨_, _, lj3⟩ := lj
  clear hne hne'
  replace h1 : (a.pusher = b ∨ a.pushed.contains b = true) → (a'.pusher = b ∨ a'.pushed.contains b = true) →
      a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time :=
    fun x y => h1 (by simpa [Act.involves] using x) (by simpa [Act.involves] using y)
  replace h2 : a.pusher = b → (a'.pusher = b ∨ a'.pushed.contains b = true) →
      a.time + 3 + P.β a ≤ a'.time ∨ a'.time + 3 ≤ a.time :=
    fun x y => h2 x (by simpa [Act.involves] using y)
  replace h3 : a'.pusher = b → (a.pusher = b ∨ a.pushed.contains b = true) →
      a'.time + 3 + P.β a' ≤ a.time ∨ a.time + 3 ≤ a'.time :=
    fun x y => h3 x (by simpa [Act.involves] using y)
  have e1 : a.pusher = b → a.pushed.contains b = false := fun h => by simpa [h] using li3
  have e2 : a'.pusher = b → a'.pushed.contains b = false := fun h => by simpa [h] using lj3
  unfold wt
  by_cases p1 : a.pusher = b <;> by_cases p2 : a'.pusher = b <;>
    by_cases q1 : a.pushed.contains b = true <;> by_cases q2 : a'.pushed.contains b = true <;>
    first
    | (exfalso; simp_all; done)
    | ((try simp only [p1, p2, q1, q2, ↓reduceIte, Bool.false_eq_true, true_implies, true_or, or_true, false_or, or_false, forall_const, or_self, false_implies, not_true, not_false_eq_true] at h1 h2 h3 ⊢) <;> omega)

theorem wt_bound (P : BetaTrace) (N : Nat) (b : Fin P.C) :
    ((Apref P.toPushTrace N).map (fun a => wt P.β b a)).sum ≤ N + 2 + P.βmax := by
  have hp : (Apref P.toPushTrace N).Pairwise (fun a a' => wt P.β b a = 0 ∨ wt P.β b a' = 0 ∨
      a.time + wt P.β b a ≤ a'.time ∨ a'.time + wt P.β b a' ≤ a.time) :=
    (wt_pairwise P b).filter (fun a => decide (a.time < N))
  have hn := flat_nodup _ _ hp
  have hl := nodup_len (N + 2 + P.βmax) _ hn (by
    intro x hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have h1 := List.mem_range.1 hi
    have h2 := (List.mem_filter.1 ha).2
    simp at h2
    have : wt P.β b a ≤ 3 + P.βmax := by
      have hbl := P.βle a (List.mem_filter.1 ha).1
      unfold wt
      obtain ⟨_, _, h3⟩ := P.limit a (List.mem_filter.1 ha).1
      by_cases p1 : a.pusher = b
      · have hq : a.pushed.contains b = false := by simpa [p1] using h3
        rw [if_pos p1, hq]; simp; exact hbl
      · rw [if_neg p1]
        by_cases q : a.pushed.contains b = true
        · rw [if_pos q]; omega
        · rw [if_neg q]; omega
    omega)
  have : (A : List (Act P.C)) → (A.flatMap (fun a => (List.range (wt P.β b a)).map (fun i => a.time + i))).length
      = (A.map (fun a => wt P.β b a)).sum := by
    intro A
    induction A with
    | nil => simp
    | cons a A ih => simp [List.flatMap_cons, ih]
  rw [this] at hl
  exact hl

/-- Per-window bound, general β: if `q * Σβ ≥ b * #actions` on `[0,N)`, then `(39 q + b) M ≤ 12 q C (N+2+βmax)`. -/
theorem key_beta (P : BetaTrace) (N b q : Nat)
    (hav : b * (Apref P.toPushTrace N).length ≤ q * ((Apref P.toPushTrace N).map P.β).sum) :
    (39 * q + b) * ((List.finRange P.C).map (fun b => ((P.pos b N).sub (P.pos b 0)).norm1)).sum
      ≤ 12 * q * (P.C * (N + 2 + P.βmax)) := by
  have hlim : ∀ a ∈ (Apref P.toPushTrace N), a.pushed.length ≤ 12 ∧ a.pushed.Nodup ∧ a.pusher ∉ a.pushed :=
    fun a ha => P.limit a (List.mem_filter.1 ha).1
  have dc2 := double_count (fun a b => a.pushed.contains b) (fun a => a.pushed.length)
      (Apref P.toPushTrace N) (by
    intro a ha
    obtain ⟨_, hnd, _⟩ := hlim a ha
    exact count_filter_eq P.C (fun b => a.pushed.contains b) a.pushed hnd (by intro b; simp))
  have hS12 : ((Apref P.toPushTrace N).map (fun a => a.pushed.length)).sum
      ≤ (Apref P.toPushTrace N).length * 12 :=
    sum_map_le_const _ _ 12 (fun a ha => (hlim a ha).1)
  have hbs : ((List.finRange P.C).map (fun b =>
      ((Apref P.toPushTrace N).map (fun a => wt P.β b a)).sum)).sum ≤ P.C * (N + 2 + P.βmax) := by
    have := sum_map_le_const (List.finRange P.C) _ (N + 2 + P.βmax) (fun b _ => wt_bound P N b)
    simpa using this
  rw [sum_swap] at hbs
  have hw : ∀ a ∈ Apref P.toPushTrace N,
      ((List.finRange P.C).map (fun b => wt P.β b a)).sum = (3 + P.β a) + 3 * a.pushed.length := by
    intro a ha
    obtain ⟨_, hnd, hnp⟩ := hlim a ha
    have e1 := count_filter_eq P.C (fun b => decide (a.pusher = b)) [a.pusher] (by simp)
      (by intro b; simp [eq_comm])
    have e2 := count_filter_eq P.C (fun b => a.pushed.contains b) a.pushed hnd (by intro b; simp)
    have : (List.finRange P.C).map (fun b => wt P.β b a) =
        (List.finRange P.C).map (fun b => (3 + P.β a) * (if decide (a.pusher = b) = true then 1 else 0)
          + 3 * (if a.pushed.contains b = true then 1 else 0)) := by
      simp [wt]
    rw [this, sum_map_add', sum_map_mul', sum_map_mul', sum_ite_eq, sum_ite_eq, e1, e2]
    simp
  rw [List.map_congr_left hw, sum_map_add', sum_map_add', sum_map_const', sum_map_mul'] at hbs
  have hmv : ((List.finRange P.C).map (fun b => ((P.pos b N).sub (P.pos b 0)).norm1)).sum
      ≤ ((List.finRange P.C).map (fun b =>
        ((Apref P.toPushTrace N).filter (fun a => a.pushed.contains b)).length)).sum :=
    sum_map_le' _ _ _ (fun b _ => move_total P.toPushTrace b N)
  rw [dc2] at hmv
  generalize ((List.finRange P.C).map (fun b => ((P.pos b N).sub (P.pos b 0)).norm1)).sum = M at *
  generalize ((Apref P.toPushTrace N).map (fun a => a.pushed.length)).sum = S at *
  generalize ((Apref P.toPushTrace N).map P.β).sum = Sb at *
  generalize (Apref P.toPushTrace N).length = Q at *
  generalize P.C * (N + 2 + P.βmax) = R at *
  have h1 := Nat.mul_le_mul_left (3 * q + b) hS12
  have h2 := Nat.mul_le_mul_left (39 * q + b) hmv
  have h7 := Nat.mul_le_mul_left (12 * q) hbs
  have h9 := Nat.mul_le_mul_left 12 hav
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h1 h2 h7 h9 hav ⊢
  have : q * (M * 39) = 39 * (q * M) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  have : q * (S * 39) = 39 * (q * S) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  have : q * (S * 3) = 3 * (q * S) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  have : q * (Q * (3 * 12)) = 36 * (q * Q) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  have : b * (Q * 12) = 12 * (b * Q) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  have : q * (Sb * 12) = 12 * (q * Sb) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  have : q * (S * (3 * 12)) = 36 * (q * S) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  have : q * (R * 12) = 12 * (q * R) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  omega

/-- General-β bound over a family, K-th trace periodic up to K periods, `βmax ≤ B`, average
`β ≥ b/q` on every window `[0,N)`. -/
theorem beta_avg_bound (F : Nat → BetaTrace) (T : Nat) (v : V3) (B b q : Nat)
    (hF : ∀ K, 0 < (F K).C ∧ (F K).toPushTrace.PeriodicUpTo K T v ∧ (F K).βmax ≤ B ∧
      ∀ N, b * (Apref (F K).toPushTrace N).length ≤ q * ((Apref (F K).toPushTrace N).map (F K).β).sum) :
    (39 * q + b) * v.norm1 ≤ 12 * q * T := by
  by_cases hc : (39 * q + b) * v.norm1 ≤ 12 * q * T
  · exact hc
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m, m = 12 * q * (2 + B) + 1 := ⟨_, rfl⟩
    obtain ⟨hC, hper, hB, hav⟩ := hF m
    have hk := key_beta (F m) (m * T) b q (hav _)
    generalize F m = P at *
    have h1 : ((P.total (m * T)).sub (P.total 0)).norm1 ≤
        ((List.finRange P.C).map (fun b => ((P.pos b (m * T)).sub (P.pos b 0)).norm1)).sum :=
      vsum_norm (fun b => P.pos b (m * T)) (fun b => P.pos b 0) (List.finRange P.C)
    have h3 : ((P.total (m * T)).sub (P.total 0)).norm1 = (P.C * m) * v.norm1 := by
      rw [hper m (Nat.le_refl _), norm_smul_part]
      have : (((P.C : Int) * (m : Int)).natAbs) = P.C * m := by omega
      rw [this]
    have h4 := Nat.mul_le_mul_left (39 * q + b) (h3 ▸ h1)
    have h5 : P.C * ((39 * q + b) * (m * v.norm1)) ≤ P.C * (12 * q * (m * T + (2 + B))) := by
      have e1 : (39 * q + b) * (P.C * m * v.norm1) = P.C * ((39 * q + b) * (m * v.norm1)) := by ac_rfl
      have e2 : 12 * q * (P.C * (m * T + 2 + P.βmax)) ≤ P.C * (12 * q * (m * T + (2 + B))) := by
        have : 12 * q * (P.C * (m * T + 2 + P.βmax)) = P.C * (12 * q * (m * T + 2 + P.βmax)) := by ac_rfl
        rw [this]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      omega
    have h6 := Nat.le_of_mul_le_mul_left h5 hC
    have h7 : 12 * q * T + 1 ≤ (39 * q + b) * v.norm1 := by omega
    have h8 := Nat.mul_le_mul_left m h7
    have e3 : (39 * q + b) * (m * v.norm1) = m * ((39 * q + b) * v.norm1) := by ac_rfl
    have e4 : 12 * q * (m * T + (2 + B)) = m * (12 * q * T) + 12 * q * (2 + B) := by
      rw [Nat.mul_add, Nat.mul_left_comm (12 * q) m T]
    rw [Nat.mul_add] at h8
    omega

/-- Constant β (Myren is `β0 = 0`): `(39 + β0) |v| ≤ 12 T`. -/
theorem beta_bound (F : Nat → BetaTrace) (T : Nat) (v : V3) (β0 : Nat)
    (hF : ∀ K, 0 < (F K).C ∧ (F K).toPushTrace.PeriodicUpTo K T v ∧ (F K).βmax ≤ β0 ∧
      ∀ a ∈ (F K).acts, (F K).β a = β0) :
    (39 + β0) * v.norm1 ≤ 12 * T := by
  have := beta_avg_bound F T v β0 β0 1 (fun K => by
    obtain ⟨h1, h2, h3, h4⟩ := hF K
    refine ⟨h1, h2, h3, fun N => ?_⟩
    have : ((Apref (F K).toPushTrace N).map (F K).β).sum = (Apref (F K).toPushTrace N).length * β0 := by
      rw [← sum_map_const']
      congr 1
      exact List.map_congr_left (fun a ha => h4 a (List.mem_filter.1 ha).1)
    rw [this, Nat.one_mul, Nat.mul_comm]; exact Nat.le_refl _)
  omega

/-- The 3,3,3,4 gt pattern: average β ≥ 1/4, so `157 |v| ≤ 48 T` (≈ 6.115 b/s). -/
theorem beta_gt4 (F : Nat → BetaTrace) (T : Nat) (v : V3) (B : Nat)
    (hF : ∀ K, 0 < (F K).C ∧ (F K).toPushTrace.PeriodicUpTo K T v ∧ (F K).βmax ≤ B ∧
      ∀ N, 1 * (Apref (F K).toPushTrace N).length ≤ 4 * ((Apref (F K).toPushTrace N).map (F K).β).sum) :
    157 * v.norm1 ≤ 48 * T := beta_avg_bound F T v B 1 4 hF

end UM.Myren
