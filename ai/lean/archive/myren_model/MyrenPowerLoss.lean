import UM.MyrenBeta
import UM.MyrenDensityProof

/-!
  UM.MyrenPowerLoss : "power-loss events" (research/ideas_more/REPORT.md, item 1), abstract part.
  Events `Ev C = (block, tick, isPulseEnd)`: a move event (flag false) is attributed to a pushed-participation of a
  non-piston block (some action at that tick pushes it); a pulse event (flag true) is an observer pulse end.
  Every action except <= X per window is attributed (via `attr`) to an event at a strictly earlier tick; one event
  serves <= K actions.  Counting gives |acts before N| <= X + K * E(N); E(N) is bounded per non-piston block by
  tick separation.  Combined with `density_bound` this gives the quadratic
     12 q V^2 + 4 u T^2 >= (13 u + 4 q) V T,  u = 12 K p,  (V = |v|_1)
  where the event rate per block is p/q: p/q = 1/g if ALL events of one block are >= g apart (report's reading,
  `CombSep`), and p/q = 1/3 + 1/r if only moves (>= 3 apart, derived from `busy`) and pulse ends (>= r apart) are separated.
-/

namespace UM.Myren

abbrev Ev (C : Nat) := Fin C × Nat × Bool

theorem one_sum {β : Type} [DecidableEq β] (S : List β) (hS : S.Nodup) (x : β) (hx : x ∈ S) :
    (S.map (fun e => if x = e then 1 else 0)).sum = 1 := by
  have hz : ∀ L : List β, (∀ e ∈ L, x ≠ e) → (L.map (fun e => if x = e then 1 else 0)).sum = 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro h
      simp [h a (by simp), ih (fun e he => h e (by simp [he]))]
  induction S with
  | nil => simp at hx
  | cons s S ih =>
    rw [List.nodup_cons] at hS
    simp only [List.map_cons, List.sum_cons]
    by_cases h : x = s
    · subst h
      rw [hz S (fun e he h' => hS.1 (h' ▸ he))]
      simp
    · have hx' : x ∈ S := by
        rcases List.mem_cons.1 hx with h' | h'
        · exact absurd h' h
        · exact h'
      rw [ih hS.2 hx']
      simp [h]

theorem fibre {α β : Type} [DecidableEq β] (f : α → β) (S : List β) (hS : S.Nodup) :
    ∀ l : List α, (∀ a ∈ l, f a ∈ S) →
    l.length ≤ (S.map (fun e => (l.filter (fun a => decide (f a = e))).length)).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have e : ∀ e, ((a :: l).filter (fun a' => decide (f a' = e))).length
        = (if f a = e then 1 else 0) + (l.filter (fun a' => decide (f a' = e))).length := by
      intro e
      simp only [List.filter_cons]
      by_cases hq : f a = e <;> simp [hq] <;> omega
    simp only [e]
    rw [sum_map_add', one_sum S hS (f a) (h a (by simp))]
    simp only [List.length_cons]; omega

theorem len_split {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases h : p a = true <;> simp [h] <;> omega

theorem flat_nodup_nat (g : Nat) : ∀ L : List Nat,
    L.Pairwise (fun a b => a + g ≤ b ∨ b + g ≤ a) →
    (L.flatMap (fun t => (List.range g).map (fun i => t + i))).Nodup := by
  intro L
  induction L with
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

/-- `g`-separated ticks below `N`: at most `(N+g)/g` of them. -/
theorem sepLen (g N : Nat) (L : List Nat)
    (hp : L.Pairwise (fun a b => a + g ≤ b ∨ b + g ≤ a)) (hlt : ∀ t ∈ L, t < N) :
    g * L.length ≤ N + g := by
  have hn := flat_nodup_nat g L hp
  have hl := nodup_len (N + g) _ hn (by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    have := hlt t ht
    omega)
  have : ∀ L : List Nat, (L.flatMap (fun t => (List.range g).map (fun i => t + i))).length = g * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp [List.flatMap_cons, ih, Nat.mul_succ]; omega
  rw [this] at hl
  exact hl

/-- If `k * Y <= k * Z + W` for all `k` then `Y <= Z`. -/
theorem lim_le (Y Z W : Nat) (h : ∀ k : Nat, k * Y ≤ k * Z + W) : Y ≤ Z := by
  by_cases hY : Y ≤ Z
  · exact hY
  · exfalso
    have h1 := h (W + 1)
    have h2 := Nat.mul_le_mul_left (W + 1) (show Z + 1 ≤ Y by omega)
    have e : (W + 1) * (Z + 1) = (W + 1) * Z + (W + 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega

structure PLTrace extends PistonTrace where
  evs : List (Ev C)
  evsNodup : evs.Nodup
  evNP : ∀ e ∈ evs, isPiston e.1 = false
  /-- a move event is attributed to a pushed-participation of that non-piston block -/
  evMove : ∀ e ∈ evs, e.2.2 = false → ∃ a ∈ acts, a.time = e.2.1 ∧ a.pushed.contains e.1 = true
  attr : Act C → Option (Ev C)
  attrMem : ∀ a ∈ acts, ∀ e, attr a = some e → e ∈ evs ∧ e.2.1 < a.time
  K : Nat
  X : Nat
  attrK : ∀ e, (acts.filter (fun a => decide (attr a = some e))).length ≤ K
  attrX : ∀ N, ((acts.filter (fun a => decide (a.time < N))).filter
      (fun a => decide (attr a = none))).length ≤ X
  r : Nat
  /-- pulse ends of one block are >= r ticks apart -/
  pulseSep : evs.Pairwise (fun e e' => e.1 = e'.1 → e.2.2 = true → e'.2.2 = true →
      e.2.1 + r ≤ e'.2.1 ∨ e'.2.1 + r ≤ e.2.1)

/-- The report's reading: ALL events (moves and pulse ends) of one block are >= g ticks apart. -/
def CombSep (Q : PLTrace) (g : Nat) : Prop :=
  Q.evs.Pairwise (fun e e' => e.1 = e'.1 → e.2.1 + g ≤ e'.2.1 ∨ e'.2.1 + g ≤ e.2.1)

def PLTrace.E (Q : PLTrace) (N : Nat) : Nat := (Q.evs.filter (fun e => decide (e.2.1 < N))).length

theorem acts_le (Q : PLTrace) (N : Nat) : (Apref Q.toPushTrace N).length ≤ Q.X + Q.K * Q.E N := by
  let EN := Q.evs.filter (fun e => decide (e.2.1 < N))
  have hnd : EN.Nodup := Q.evsNodup.filter _
  have hS : (none :: EN.map some).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp, List.Pairwise.map _ (fun a b h h' => h (Option.some.inj h')) hnd⟩
  have hf := fibre Q.attr _ hS (Apref Q.toPushTrace N) (by
    intro a ha
    have hm := List.mem_filter.1 ha
    have ht := hm.2
    simp only [decide_eq_true_eq] at ht
    cases h : Q.attr a with
    | none => simp
    | some e =>
      have := Q.attrMem a hm.1 e h
      simp only [List.mem_cons, List.mem_map]
      right
      exact ⟨e, List.mem_filter.2 ⟨this.1, by simp; omega⟩, rfl⟩)
  simp only [List.map_cons, List.sum_cons, List.map_map] at hf
  have h1 : ((Apref Q.toPushTrace N).filter (fun a => decide (Q.attr a = none))).length ≤ Q.X := Q.attrX N
  have h2 : (EN.map ((fun e => ((Apref Q.toPushTrace N).filter (fun a => decide (Q.attr a = e))).length) ∘ some)).sum
      ≤ EN.length * Q.K :=
    sum_map_le_const EN _ Q.K (fun e _ =>
      Nat.le_trans (((List.filter_sublist).filter _).length_le) (Q.attrK e))
  have e : Q.K * Q.E N = EN.length * Q.K := Nat.mul_comm _ _
  omega

theorem blk_sep (Q : PLTrace) (g N : Nat) (b : Fin Q.C) (κ : Ev Q.C → Bool)
    (hp : Q.evs.Pairwise (fun e e' => e.1 = e'.1 → κ e = true → κ e' = true →
      e.2.1 + g ≤ e'.2.1 ∨ e'.2.1 + g ≤ e.2.1)) :
    g * (((Q.evs.filter (fun e => decide (e.2.1 < N))).filter (fun e => decide (e.1 = b))).filter κ).length
      ≤ N + g := by
  have hsub : (((Q.evs.filter (fun e => decide (e.2.1 < N))).filter (fun e => decide (e.1 = b))).filter κ).Sublist
      Q.evs := ((List.filter_sublist).trans List.filter_sublist).trans List.filter_sublist
  have hp' := (hp.sublist hsub).imp_of_mem (fun {e e'} he he' h => by
    simp only [List.mem_filter, decide_eq_true_eq] at he he'
    obtain ⟨⟨⟨_, _⟩, h1⟩, h2⟩ := he
    obtain ⟨⟨⟨_, _⟩, h1'⟩, h2'⟩ := he'
    exact h (by rw [h1, h1']) h2 h2')
  have := sepLen g N _ (List.pairwise_map.2 hp') (by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    simp only [List.mem_filter, decide_eq_true_eq] at he
    exact he.1.1.2)
  simpa using this

abbrev NL (Q : PLTrace) : List (Fin Q.C) := (List.finRange Q.C).filter (fun b => !Q.isPiston b)

theorem NL_len (Q : PLTrace) : (NL Q).length = Q.C - Q.nP := by
  have := len_split Q.isPiston (List.finRange Q.C)
  have h2 : Q.nP = ((List.finRange Q.C).filter Q.isPiston).length := rfl
  simp only [List.length_finRange] at this
  simp only [NL]; omega

theorem nP_le (Q : PLTrace) : Q.nP ≤ Q.C := by
  have := len_split Q.isPiston (List.finRange Q.C)
  have h2 : Q.nP = ((List.finRange Q.C).filter Q.isPiston).length := rfl
  simp only [List.length_finRange] at this
  omega

theorem E_gen (Q : PLTrace) (q p pad N : Nat)
    (hb : ∀ b : Fin Q.C, q * (((Q.evs.filter (fun e => decide (e.2.1 < N))).filter
      (fun e => decide (e.1 = b))).length) ≤ p * (N + pad)) :
    q * Q.E N ≤ p * (Q.C - Q.nP) * (N + pad) := by
  have hnd : (NL Q).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have hfib := fibre (fun e : Ev Q.C => e.1) (NL Q) hnd (Q.evs.filter (fun e => decide (e.2.1 < N))) (by
    intro e he
    have hm := (List.mem_filter.1 he).1
    have := Q.evNP e hm
    simp [NL, this])
  have h1 : ((NL Q).map (fun b => q * (((Q.evs.filter (fun e => decide (e.2.1 < N))).filter
      (fun e => decide (e.1 = b))).length))).sum ≤ (NL Q).length * (p * (N + pad)) :=
    sum_map_le_const _ _ _ (fun b _ => hb b)
  rw [sum_map_mul'] at h1
  have h2 := Nat.mul_le_mul_left q hfib
  have e1 : Q.E N = (Q.evs.filter (fun e => decide (e.2.1 < N))).length := rfl
  have e2 : (NL Q).length * (p * (N + pad)) = p * (Q.C - Q.nP) * (N + pad) := by
    rw [NL_len]; ac_rfl
  rw [e1]
  omega

theorem E_comb (Q : PLTrace) (g N : Nat) (hg : CombSep Q g) :
    g * Q.E N ≤ 1 * (Q.C - Q.nP) * (N + g) := by
  apply E_gen
  intro b
  have := blk_sep Q g N b (fun _ => true) (hg.imp (fun h h1 _ _ => h h1))
  have e : ∀ l : List (Ev Q.C), l.filter (fun _ => true) = l := fun l => by simp
  rw [e] at this
  simpa using this

theorem movePW (Q : PLTrace) : Q.evs.Pairwise (fun e e' => e.1 = e'.1 → (!e.2.2) = true → (!e'.2.2) = true →
    e.2.1 + 3 ≤ e'.2.1 ∨ e'.2.1 + 3 ≤ e.2.1) := by
  refine (Q.evsNodup).imp_of_mem (fun {e e'} he he' hne hb k1 k2 => ?_)
  have k1' : e.2.2 = false := by simpa using k1
  have k2' : e'.2.2 = false := by simpa using k2
  obtain ⟨a, ha, hat, hap⟩ := Q.evMove e he k1'
  obtain ⟨a', ha', hat', hap'⟩ := Q.evMove e' he' k2'
  have ht : e.2.1 ≠ e'.2.1 := by
    intro h
    apply hne
    obtain ⟨b, t, k⟩ := e
    obtain ⟨b', t', k'⟩ := e'
    simp only at hb h k1' k2'
    subst hb h k1' k2'
    rfl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha'
  have hij : (⟨i, hi⟩ : Fin Q.acts.length) ≠ ⟨j, hj⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    subst this
    exact ht (hat.symm.trans hat')
  have := Q.busy ⟨i, hi⟩ ⟨j, hj⟩ e.1 hij (by simp only [Act.involves, Bool.or_eq_true]; exact Or.inr hap)
    (by
      have h := hap'
      rw [← hb] at h
      simp only [Act.involves, Bool.or_eq_true]; exact Or.inr h)
  simp only [Fin.getElem_fin] at this
  omega

theorem E_sep (Q : PLTrace) (N : Nat) :
    3 * Q.r * Q.E N ≤ (Q.r + 3) * (Q.C - Q.nP) * (N + 6) := by
  apply E_gen
  intro b
  let L := (Q.evs.filter (fun e => decide (e.2.1 < N))).filter (fun e => decide (e.1 = b))
  have hs := len_split (fun e : Ev Q.C => e.2.2) L
  have hm := blk_sep Q 3 N b (fun e => !e.2.2) (movePW Q)
  have hpp := blk_sep Q Q.r N b (fun e => e.2.2) (Q.pulseSep.imp (fun h h1 h2 h3 => h h1 h2 h3))
  have hm' := Nat.mul_le_mul_left Q.r hm
  have hp' := Nat.mul_le_mul_left 3 hpp
  generalize (L.filter (fun e => e.2.2)).length = Ep at *
  generalize (L.filter (fun e => !e.2.2)).length = Em at *
  generalize L.length = Lh at *
  subst hs
  grind

/-- Source bound from events: `q * C * |v| <= 12 K p (C - nP) T`. -/
theorem pl_source (F : Nat → PLTrace) (T : Nat) (v : V3) (c n κ χ p q pad : Nat)
    (hF : ∀ k, (F k).C = c ∧ (F k).nP = n ∧ (F k).K = κ ∧ (F k).X = χ ∧
      (F k).toPushTrace.PeriodicUpTo k T v ∧ ∀ N, q * (F k).E N ≤ p * (c - n) * (N + pad)) :
    q * (c * v.norm1) ≤ 12 * κ * p * (c - n) * T := by
  apply lim_le _ _ (12 * q * χ + 12 * κ * p * (c - n) * pad)
  intro k
  obtain ⟨hc, hn, hK, hX, hper, hE⟩ := hF k
  have hE := hE (k * T)
  have hper := hper k (Nat.le_refl _)
  rw [← hc, ← hn, ← hK, ← hX] at *
  generalize F k = Q at *
  have hS := dens_all Q.toPistonTrace (k * T)
  have hS12 := dens_S12 Q.toPistonTrace (k * T)
  have hA := acts_le Q (k * T)
  have e1 : ((Q.toPushTrace.total (k * T)).sub (Q.toPushTrace.total 0)).norm1 = (Q.C * k) * v.norm1 := by
    rw [hper, norm_smul_part]
    have : (((Q.C : Int) * (k : Int)).natAbs) = Q.C * k := by omega
    rw [this]
  have hS' : Q.C * k * v.norm1 ≤ ((Apref Q.toPushTrace (k * T)).map (fun a => a.pushed.length)).sum := by
    rw [← e1]; exact hS
  generalize ((Apref Q.toPushTrace (k * T)).map (fun a => a.pushed.length)).sum = S at *
  generalize (Apref Q.toPushTrace (k * T)).length = A at *
  generalize Q.E (k * T) = E at *
  generalize v.norm1 = V at *
  generalize Q.C - Q.nP = m at *
  have h1 : q * (Q.C * k * V) ≤ q * (12 * (Q.X + Q.K * E)) := Nat.mul_le_mul_left q (by omega)
  have h2 := Nat.mul_le_mul_left (12 * Q.K) hE
  grind

/-- Pure arithmetic: density + source bound give the quadratic. -/
theorem quad_arith (V T u q n m : Nat) (hc : 0 < n + m)
    (hI : V * (n + m + 12 * n) ≤ 4 * n * T) (hII : q * ((n + m) * V) ≤ u * m * T) :
    13 * V ≤ 4 * T ∧ (13 * u + 4 * q) * (V * T) ≤ 12 * q * (V * V) + 4 * u * (T * T) := by
  have h13 : 13 * V ≤ 4 * T := by
    refine Nat.not_lt.1 fun h => ?_
    have h1 := Nat.mul_le_mul_left n (show 4 * T + 1 ≤ 13 * V by omega)
    have hV : 0 < V := by omega
    have h2 := Nat.mul_pos hV hc
    grind
  have hqV : q * V ≤ u * T := by
    refine Nat.not_lt.1 fun h => ?_
    have h1 := Nat.mul_le_mul_left (n + m) (show u * T + 1 ≤ q * V by omega)
    have h2 := Nat.mul_le_mul_right T (Nat.mul_le_mul_left u (show m ≤ n + m by omega))
    grind
  obtain ⟨w, hw⟩ : ∃ w, w + 12 * V = 4 * T := ⟨4 * T - 12 * V, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, z + q * V = u * T := ⟨u * T - q * V, by omega⟩
  have hI' : V * (n + m) ≤ n * w := by
    have := congrArg (fun x => n * x) hw
    grind
  have hII' : u * n * T ≤ (n + m) * z := by
    have := congrArg (fun x => (n + m) * x) hz
    grind
  have h3 := Nat.mul_le_mul_right (u * T) hI'
  have h4 := Nat.mul_le_mul_left w hII'
  have h5 : (n + m) * (V * u * T) ≤ (n + m) * (w * z) := by grind
  have h6 := Nat.le_of_mul_le_mul_left h5 hc
  have e1 : (w + 12 * V) * (z + q * V) = (4 * T) * (u * T) := by rw [hw, hz]
  have e2 : (w + 12 * V) * (q * V) = (4 * T) * (q * V) := by rw [hw]
  have e3 : (z + q * V) * (12 * V) = (u * T) * (12 * V) := by rw [hz]
  exact ⟨h13, by grind⟩

theorem prod_facts (x y a b : Int) (hP : 1 ≤ b * x - a * y) (hQ : 0 ≤ 4 * y - 13 * x) (hy : 0 ≤ y) :
    0 ≤ (b * x - a * y) * (4 * y - 13 * x) ∧ y ≤ y * (b * x - a * y) ∧ 0 ≤ y * (4 * y - 13 * x) := by
  refine ⟨Int.mul_nonneg (by omega) hQ, ?_, Int.mul_nonneg hy hQ⟩
  have := Int.mul_le_mul_of_nonneg_left hP hy
  simpa using this

structure PLFam (F : Nat → PLTrace) (T : Nat) (v : V3) (c n κ χ : Nat) : Prop where
  C : ∀ k, (F k).C = c
  nP : ∀ k, (F k).nP = n
  K : ∀ k, (F k).K = κ
  X : ∀ k, (F k).X = χ
  per : ∀ k, (F k).toPushTrace.PeriodicUpTo k T v
  perP : ∀ k, (F k).toPistonTrace.PeriodicPUpTo k T v

theorem pl_quad (F : Nat → PLTrace) (T : Nat) (v : V3) (c n κ χ p q pad : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n κ χ) (hE : ∀ k N, q * (F k).E N ≤ p * (c - n) * (N + pad)) :
    13 * v.norm1 ≤ 4 * T ∧
    (13 * (12 * κ * p) + 4 * q) * (v.norm1 * T) ≤ 12 * q * (v.norm1 * v.norm1) + 4 * (12 * κ * p) * (T * T) := by
  have hI := density_bound (fun K => (F K).toPistonTrace) T v c n hc
    (fun K => ⟨hF.C K, hF.nP K, hF.per K, hF.perP K⟩)
  have hII := pl_source F T v c n κ χ p q pad
    (fun k => ⟨hF.C k, hF.nP k, hF.K k, hF.X k, hF.per k, hE k⟩)
  have hn : n ≤ c := by
    have := nP_le (F 0); rw [hF.C 0, hF.nP 0] at this; exact this
  obtain ⟨m, rfl⟩ : ∃ m, c = n + m := ⟨c - n, by omega⟩
  rw [Nat.add_sub_cancel_left] at hII
  exact quad_arith v.norm1 T (12 * κ * p) q n m hc hI hII

/-- Report's reading: all events of one block >= g apart. -/
theorem pl_comb (F : Nat → PLTrace) (T : Nat) (v : V3) (c n κ χ g : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n κ χ) (hs : ∀ k, CombSep (F k) g) :
    13 * v.norm1 ≤ 4 * T ∧
    (13 * (12 * κ * 1) + 4 * g) * (v.norm1 * T) ≤ 12 * g * (v.norm1 * v.norm1) + 4 * (12 * κ * 1) * (T * T) :=
  pl_quad F T v c n κ χ 1 g g hc hF (fun k N => by
    have := E_comb (F k) g N (hs k)
    rwa [hF.C k, hF.nP k] at this)

/-- Moves >= 3 apart (derived from `busy`), pulse ends >= r apart (field `r`): rate 1/3 + 1/r. -/
theorem pl_sep (F : Nat → PLTrace) (T : Nat) (v : V3) (c n κ χ r : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n κ χ) (hr : ∀ k, (F k).r = r) :
    13 * v.norm1 ≤ 4 * T ∧
    (13 * (12 * κ * (r + 3)) + 4 * (3 * r)) * (v.norm1 * T)
      ≤ 12 * (3 * r) * (v.norm1 * v.norm1) + 4 * (12 * κ * (r + 3)) * (T * T) :=
  pl_quad F T v c n κ χ (r + 3) (3 * r) 6 hc hF (fun k N => by
    have := E_sep (F k) N
    rwa [hF.C k, hF.nP k, hr k] at this)

theorem lin_A11_3 (V T : Nat) (h13 : 13 * V ≤ 4 * T)
    (hq : (13 * (12 * 11 * 1) + 4 * 3) * (V * T) ≤ 12 * 3 * (V * V) + 4 * (12 * 11 * 1) * (T * T)) :
    100000 * V ≤ 30753 * T := by
  refine Nat.not_lt.1 fun hc => ?_
  obtain ⟨p1, p2, p3⟩ := prod_facts (V : Int) (T : Int) 30753 100000 (by omega) (by omega) (by omega)
  have hq' : (((13 * (12 * 11 * 1) + 4 * 3) : Nat) : Int) * ((V : Int) * (T : Int))
      ≤ ((12 * 3 : Nat) : Int) * ((V : Int) * (V : Int)) + ((4 * (12 * 11 * 1) : Nat) : Int) * ((T : Int) * (T : Int)) := by
    exact_mod_cast hq
  grind

theorem lin_A11_2 (V T : Nat) (h13 : 13 * V ≤ 4 * T)
    (hq : (13 * (12 * 11 * 1) + 4 * 2) * (V * T) ≤ 12 * 2 * (V * V) + 4 * (12 * 11 * 1) * (T * T)) :
    100000 * V ≤ 30759 * T := by
  refine Nat.not_lt.1 fun hc => ?_
  obtain ⟨p1, p2, p3⟩ := prod_facts (V : Int) (T : Int) 30759 100000 (by omega) (by omega) (by omega)
  have hq' : (((13 * (12 * 11 * 1) + 4 * 2) : Nat) : Int) * ((V : Int) * (T : Int))
      ≤ ((12 * 2 : Nat) : Int) * ((V : Int) * (V : Int)) + ((4 * (12 * 11 * 1) : Nat) : Int) * ((T : Int) * (T : Int)) := by
    exact_mod_cast hq
  grind

theorem lin_A10_2 (V T : Nat) (h13 : 13 * V ≤ 4 * T)
    (hq : (13 * (12 * 10 * 1) + 4 * 2) * (V * T) ≤ 12 * 2 * (V * V) + 4 * (12 * 10 * 1) * (T * T)) :
    100000 * V ≤ 30758 * T := by
  refine Nat.not_lt.1 fun hc => ?_
  obtain ⟨p1, p2, p3⟩ := prod_facts (V : Int) (T : Int) 30758 100000 (by omega) (by omega) (by omega)
  have hq' : (((13 * (12 * 10 * 1) + 4 * 2) : Nat) : Int) * ((V : Int) * (T : Int))
      ≤ ((12 * 2 : Nat) : Int) * ((V : Int) * (V : Int)) + ((4 * (12 * 10 * 1) : Nat) : Int) * ((T : Int) * (T : Int)) := by
    exact_mod_cast hq
  grind

theorem lin_B11_3 (V T : Nat) (h13 : 13 * V ≤ 4 * T)
    (hq : (13 * (12 * 11 * (3 + 3)) + 4 * (3 * 3)) * (V * T) ≤ 12 * (3 * 3) * (V * V) + 4 * (12 * 11 * (3 + 3)) * (T * T)) :
    100000 * V ≤ 30762 * T := by
  refine Nat.not_lt.1 fun hc => ?_
  obtain ⟨p1, p2, p3⟩ := prod_facts (V : Int) (T : Int) 30762 100000 (by omega) (by omega) (by omega)
  have hq' : (((13 * (12 * 11 * (3 + 3)) + 4 * (3 * 3)) : Nat) : Int) * ((V : Int) * (T : Int))
      ≤ ((12 * (3 * 3) : Nat) : Int) * ((V : Int) * (V : Int)) + ((4 * (12 * 11 * (3 + 3)) : Nat) : Int) * ((T : Int) * (T : Int)) := by
    exact_mod_cast hq
  grind

theorem lin_B11_2 (V T : Nat) (h13 : 13 * V ≤ 4 * T)
    (hq : (13 * (12 * 11 * (2 + 3)) + 4 * (3 * 2)) * (V * T) ≤ 12 * (3 * 2) * (V * V) + 4 * (12 * 11 * (2 + 3)) * (T * T)) :
    100000 * V ≤ 30763 * T := by
  refine Nat.not_lt.1 fun hc => ?_
  obtain ⟨p1, p2, p3⟩ := prod_facts (V : Int) (T : Int) 30763 100000 (by omega) (by omega) (by omega)
  have hq' : (((13 * (12 * 11 * (2 + 3)) + 4 * (3 * 2)) : Nat) : Int) * ((V : Int) * (T : Int))
      ≤ ((12 * (3 * 2) : Nat) : Int) * ((V : Int) * (V : Int)) + ((4 * (12 * 11 * (2 + 3)) : Nat) : Int) * ((T : Int) * (T : Int)) := by
    exact_mod_cast hq
  grind

theorem cor_A11_3 (F : Nat → PLTrace) (T : Nat) (v : V3) (c n χ : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n 11 χ) (hs : ∀ k, CombSep (F k) 3) :
    100000 * v.norm1 ≤ 30753 * T := by
  obtain ⟨h1, h2⟩ := pl_comb F T v c n 11 χ 3 hc hF hs
  exact lin_A11_3 _ _ h1 h2

theorem cor_A11_2 (F : Nat → PLTrace) (T : Nat) (v : V3) (c n χ : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n 11 χ) (hs : ∀ k, CombSep (F k) 2) :
    100000 * v.norm1 ≤ 30759 * T := by
  obtain ⟨h1, h2⟩ := pl_comb F T v c n 11 χ 2 hc hF hs
  exact lin_A11_2 _ _ h1 h2

theorem cor_A10_2 (F : Nat → PLTrace) (T : Nat) (v : V3) (c n χ : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n 10 χ) (hs : ∀ k, CombSep (F k) 2) :
    100000 * v.norm1 ≤ 30758 * T := by
  obtain ⟨h1, h2⟩ := pl_comb F T v c n 10 χ 2 hc hF hs
  exact lin_A10_2 _ _ h1 h2

theorem cor_B11_3 (F : Nat → PLTrace) (T : Nat) (v : V3) (c n χ : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n 11 χ) (hr : ∀ k, (F k).r = 3) :
    100000 * v.norm1 ≤ 30762 * T := by
  obtain ⟨h1, h2⟩ := pl_sep F T v c n 11 χ 3 hc hF hr
  exact lin_B11_3 _ _ h1 h2

theorem cor_B11_2 (F : Nat → PLTrace) (T : Nat) (v : V3) (c n χ : Nat) (hc : 0 < c)
    (hF : PLFam F T v c n 11 χ) (hr : ∀ k, (F k).r = 2) :
    100000 * v.norm1 ≤ 30763 * T := by
  obtain ⟨h1, h2⟩ := pl_sep F T v c n 11 χ 2 hc hF hr
  exact lin_B11_2 _ _ h1 h2

end UM.Myren
