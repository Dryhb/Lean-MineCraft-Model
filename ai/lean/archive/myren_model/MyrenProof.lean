import UM.Myren

/-! Proof of `UM.Myren.MyrenBound` (Myren's push-limit speed bound), following the plan in `UM/Myren.lean`. -/

namespace UM.Myren

/-! ### Generic list lemmas -/

theorem sum_map_add' {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul' {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    (l.map (fun x => k * f x)).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_const' {α : Type} (l : List α) (k : Nat) :
    (l.map (fun _ => k)).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul]; omega

theorem sum_map_le' {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_le_const {α : Type} (l : List α) (f : α → Nat) (M : Nat) (h : ∀ x ∈ l, f x ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  have := sum_map_le' l f (fun _ => M) h
  rwa [sum_map_const'] at this

theorem nodup_len (M : Nat) : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < M) → l.length ≤ M := by
  induction M with
  | zero =>
    intro l _ h
    cases l with
    | nil => simp
    | cons a l => exact absurd (h a (by simp)) (by omega)
  | succ M ih =>
    intro l hn h
    by_cases hm : M ∈ l
    · have h1 := ih (l.erase M) (hn.erase M) (by
        intro x hx
        have h3 := (List.Nodup.mem_erase_iff hn).1 hx
        have h4 := h x h3.2
        have h5 := h3.1
        omega)
      have := List.length_erase_of_mem hm
      have : 0 < l.length := List.length_pos_of_mem hm
      omega
    · exact Nat.le_succ_of_le (ih l hn (fun x hx => by
        have := h x hx
        have : x ≠ M := fun e => hm (e ▸ hx)
        omega))

theorem sum_ite_eq {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun b => if p b = true then 1 else 0)).sum = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : p a = true <;> simp [h] <;> omega

/-! ### Double counting over blocks -/

theorem count_filter_eq (C : Nat) (p : Fin C → Bool) (l : List (Fin C)) (hn : l.Nodup)
    (h : ∀ b, p b = true ↔ b ∈ l) : (List.finRange C).countP p = l.length := by
  rw [List.countP_eq_length_filter]
  have h1 : ((List.finRange C).filter p).Nodup := List.Pairwise.filter p (List.nodup_finRange C)
  have : ((List.finRange C).filter p).Perm l :=
    (List.perm_ext_iff_of_nodup h1 hn).2 (by intro a; simp [h])
  exact this.length_eq

theorem double_count {C : Nat} (q : Act C → Fin C → Bool) (w : Act C → Nat) :
    ∀ A : List (Act C), (∀ a ∈ A, (List.finRange C).countP (q a) = w a) →
    ((List.finRange C).map (fun b => (A.filter (fun a => q a b)).length)).sum = (A.map w).sum := by
  intro A
  induction A with
  | nil =>
    intro _
    have := sum_map_const' (List.finRange C) 0
    simpa using this
  | cons a A ih =>
    intro h
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have e : ∀ b, ((a :: A).filter (fun a' => q a' b)).length
        = (if q a b = true then 1 else 0) + (A.filter (fun a' => q a' b)).length := by
      intro b
      simp only [List.filter_cons]
      by_cases hq : q a b = true <;> simp [hq] <;> omega
    simp only [e]
    rw [sum_map_add', sum_ite_eq, ih', h a (by simp)]
    simp only [List.map_cons, List.sum_cons]

/-- Actions strictly before tick `N`. -/
abbrev Apref (P : PushTrace) (N : Nat) : List (Act P.C) := P.acts.filter (fun a => decide (a.time < N))

/-! ### Per-block busy bound -/

theorem busy_pairwise (P : PushTrace) : P.acts.Pairwise (fun a a' => ∀ b, a.involves b = true →
    a'.involves b = true → a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij b h1 h2
  exact P.busy ⟨i, hi⟩ ⟨j, hj⟩ b (by intro e; have := congrArg Fin.val e; simp at this; omega) h1 h2

theorem busy_bound (P : PushTrace) (N : Nat) (b : Fin P.C) :
    3 * ((Apref P N).filter (fun a => a.involves b)).length ≤ N + 2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = (Apref P N).filter (fun a => a.involves b) := ⟨_, rfl⟩
  rw [← hL]
  have hp : L.Pairwise (fun a a' => a.time / 3 ≠ a'.time / 3) := by
    have h0 := (busy_pairwise P).filter (fun a => decide (a.time < N))
    have h1 := h0.filter (fun a => a.involves b)
    rw [← hL] at h1
    refine List.Pairwise.imp_of_mem ?_ h1
    intro a a' ha ha' h
    rw [hL] at ha ha'
    have ha1 := (List.mem_filter.1 ha).2
    have ha2 := (List.mem_filter.1 ha').2
    have := h b ha1 ha2
    omega
  have hn : (L.map (fun a => a.time / 3)).Nodup := List.pairwise_map.2 hp
  have := nodup_len ((N + 2) / 3) _ hn (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [hL] at ha
    have := (List.mem_filter.1 (List.mem_filter.1 ha).1).2
    simp at this
    omega)
  rw [List.length_map] at this
  omega

/-! ### Movement bound -/

theorem count_step (L : List (Act C)) (t : Nat) (c : Act C → Bool) :
    ((L.filter (fun a => decide (a.time < t + 1))).filter c).length
      = ((L.filter (fun a => decide (a.time < t))).filter c).length
        + (L.filter (fun a => a.time == t && c a)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih
    simp only [List.filter_filter] at ih'
    simp only [List.filter_filter]
    by_cases hc : c a = true
    · by_cases h1 : a.time < t
      · have h2 : a.time < t + 1 := by omega
        have h3 : (a.time == t) = false := by simp; omega
        simp [List.filter_cons, h1, h2, h3, hc] <;> omega
      · by_cases h2 : a.time = t
        · simp [List.filter_cons, h1, h2, hc] <;> omega
        · have h3 : ¬ a.time < t + 1 := by omega
          simp [List.filter_cons, h1, h3, h2, hc] <;> omega
    · by_cases h1 : a.time < t
      · have h2 : a.time < t + 1 := by omega
        have h3 : (a.time == t) = false := by simp; omega
        simp [List.filter_cons, h1, h2, h3, hc] <;> omega
      · by_cases h2 : a.time = t
        · simp [List.filter_cons, h1, h2, hc] <;> omega
        · have h3 : ¬ a.time < t + 1 := by omega
          simp [List.filter_cons, h1, h3, h2, hc] <;> omega

theorem tri (a b c : V3) : (a.sub c).norm1 ≤ (a.sub b).norm1 + (b.sub c).norm1 := by
  simp only [V3.sub, V3.norm1]; omega

theorem move_total (P : PushTrace) (b : Fin P.C) (N : Nat) :
    ((P.pos b N).sub (P.pos b 0)).norm1
      ≤ ((Apref P N).filter (fun a => a.pushed.contains b)).length := by
  simp only [Apref]
  induction N with
  | zero => simp [V3.sub, V3.norm1]
  | succ N ih =>
    rw [count_step]
    have h1 := P.move b N
    have h2 := tri (P.pos b (N + 1)) (P.pos b N) (P.pos b 0)
    omega

/-! ### Vector sums -/

theorem vsum_norm (f g : Fin C → V3) : ∀ l : List (Fin C),
    ((vsum (l.map f)).sub (vsum (l.map g))).norm1 ≤ (l.map (fun b => ((f b).sub (g b)).norm1)).sum := by
  intro l
  induction l with
  | nil => simp [vsum, V3.zero, V3.sub, V3.norm1]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, vsum]
    simp only [V3.add, V3.sub, V3.norm1] at ih ⊢
    omega

theorem norm_smul_part (a v : V3) (m : Int) :
    ((a.add (V3.smul m v)).sub a).norm1 = m.natAbs * v.norm1 := by
  have e1 : ∀ x y : Int, x + m * y - x = m * y := fun x y => by generalize m * y = z; omega
  simp only [V3.add, V3.sub, V3.smul, V3.norm1, e1, Int.natAbs_mul, Nat.mul_add]

/-! ### Main estimate -/

theorem key (P : PushTrace) (N : Nat) :
    13 * ((List.finRange P.C).map (fun b => ((P.pos b N).sub (P.pos b 0)).norm1)).sum
      ≤ 4 * (P.C * (N + 2)) := by
  have hlim : ∀ a ∈ (Apref P N), a.pushed.length ≤ 12 ∧ a.pushed.Nodup ∧ a.pusher ∉ a.pushed :=
    fun a ha => P.limit a (List.mem_filter.1 ha).1
  -- double counting of involvement
  have dc1 := double_count (fun a b => a.involves b) (fun a => a.pushed.length + 1) (Apref P N) (by
    intro a ha
    obtain ⟨_, hnd, hnp⟩ := hlim a ha
    have := count_filter_eq P.C (fun b => a.involves b) (a.pusher :: a.pushed)
      (List.nodup_cons.2 ⟨hnp, hnd⟩) (by
        intro b
        simp [Act.involves]
        constructor
        · rintro (h | h)
          · exact Or.inl h.symm
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h.symm
          · exact Or.inr h)
    simpa using this)
  -- double counting of pushing
  have dc2 := double_count (fun a b => a.pushed.contains b) (fun a => a.pushed.length)
      (Apref P N) (by
    intro a ha
    obtain ⟨_, hnd, _⟩ := hlim a ha
    exact count_filter_eq P.C (fun b => a.pushed.contains b) a.pushed hnd (by intro b; simp))
  have hS12 : ((Apref P N).map (fun a => a.pushed.length)).sum ≤ (Apref P N).length * 12 :=
    sum_map_le_const (Apref P N) _ 12 (fun a ha => (hlim a ha).1)
  have hW : ((Apref P N).map (fun a => a.pushed.length + 1)).sum
      = ((Apref P N).map (fun a => a.pushed.length)).sum + (Apref P N).length := by
    rw [sum_map_add', sum_map_const']; omega
  -- busy bound summed over blocks
  have hbs : ((List.finRange P.C).map (fun b => 3 * ((Apref P N).filter (fun a => a.involves b)).length)).sum
      ≤ P.C * (N + 2) := by
    have := sum_map_le_const (List.finRange P.C)
      (fun b => 3 * ((Apref P N).filter (fun a => a.involves b)).length) (N + 2)
      (fun b _ => busy_bound P N b)
    simpa using this
  rw [sum_map_mul', dc1] at hbs
  -- movement
  have hmv : ((List.finRange P.C).map (fun b => ((P.pos b N).sub (P.pos b 0)).norm1)).sum
      ≤ ((List.finRange P.C).map (fun b =>
        ((Apref P N).filter (fun a => a.pushed.contains b)).length)).sum :=
    sum_map_le' _ _ _ (fun b _ => move_total P b N)
  rw [dc2] at hmv
  omega

theorem arith (c w T S : Nat) (hc : 0 < c) (h3 : c * 9 * w ≤ S)
    (hk : 13 * S ≤ 4 * (c * (9 * T + 2))) : 117 * w ≤ 36 * T + 8 := by
  have a1 : c * 9 * w = 9 * (c * w) := by ac_rfl
  have a2 : c * (9 * T + 2) = 9 * (c * T) + 2 * c := by
    rw [Nat.mul_add]
    have : c * (9 * T) = 9 * (c * T) := by ac_rfl
    omega
  have a3 : c * (117 * w) = 117 * (c * w) := by ac_rfl
  have a4 : c * (36 * T + 8) = 36 * (c * T) + 8 * c := by
    rw [Nat.mul_add]
    have : c * (36 * T) = 36 * (c * T) := by ac_rfl
    omega
  have : c * (117 * w) ≤ c * (36 * T + 8) := by omega
  exact Nat.le_of_mul_le_mul_left this hc

theorem myren_bound : MyrenBound := by
  intro F T v hF
  have hC := (hF 9).1
  have hper := (hF 9).2
  generalize F 9 = P at *
  by_cases hc : 13 * v.norm1 ≤ 4 * T
  · exact hc
  · exfalso
    have hk := key P (9 * T)
    have h1 : ((P.total (9 * T)).sub (P.total 0)).norm1 ≤
        ((List.finRange P.C).map (fun b => ((P.pos b (9 * T)).sub (P.pos b 0)).norm1)).sum :=
      vsum_norm (fun b => P.pos b (9 * T)) (fun b => P.pos b 0) (List.finRange P.C)
    have h3 : ((P.total (9 * T)).sub (P.total 0)).norm1 = (P.C * 9) * v.norm1 := by
      rw [hper 9 (Nat.le_refl _), norm_smul_part]
      have : (((P.C : Int) * ((9 : Nat) : Int)).natAbs) = P.C * 9 := by omega
      rw [this]
    have := arith P.C v.norm1 T _ hC (by omega) hk
    omega

end UM.Myren
