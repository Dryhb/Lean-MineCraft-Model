import UM.PassLemma

namespace UM.Myren
open Classical

namespace RowSingle

/-- one-piston potential -/
noncomputable def psi (xt inv imm : Nat) (u : Int) (ext : Prop) : Nat :=
  if 1 ≤ u then 3 else if u ≤ -2 then 0 else
  if u = 0 then (if ext then 3 else 3 - (inv - xt)) else (if ext then 0 else xt - max inv imm)

noncomputable def need (xt : Nat) (u : Int) (xm qm : Prop) : Nat :=
  if xt = 0 ∧ ¬xm ∧ ((u = 0 ∧ ¬qm) ∨ (u = -1 ∧ qm)) then 1 else 0

theorem psi_le (xt inv imm : Nat) (u : Int) (ext : Prop) (h : xt ≤ 2) : psi xt inv imm u ext ≤ 3 := by
  unfold psi; (repeat' split) <;> omega

theorem step_ineq (xt inv imm xt' inv' imm' : Nat) (u : Int) (ext ext' xm qm act ret cut : Prop)
    (hxt : xt ≤ 2) (hinv : inv ≤ 2) (himm : imm ≤ 2)
    (h1 : xm → xt = 0) (h2 : xt' = if xm then 2 else xt - 1)
    (h3 : (act ∨ qm) → inv = 0) (h4 : inv' = if (act ∨ qm) then 2 else inv - 1)
    (h5 : ¬ (act ∧ qm)) (h6 : qm → ¬ext ∧ imm = 0) (h7 : act → ¬ext)
    (h8 : ret → act ∨ ext) (h9 : imm' = if ret then 2 else imm - 1)
    (h10 : ext' ↔ ((act ∨ ext) ∧ ¬ret))
    (h11 : cut → xm ∧ u = 0 ∧ (act ∨ ext)) :
    psi xt' inv' imm' (u + (if qm then 1 else 0) - (if xm then 1 else 0)) ext' + (if cut then 3 else 0)
      ≤ psi xt inv imm u ext + need xt u xm qm := by
  unfold psi need
  subst h2 h4 h9
  by_cases a1 : xm <;> by_cases a2 : qm <;> by_cases a3 : act <;> by_cases a4 : ret <;>
    by_cases a5 : cut <;> by_cases a6 : ext <;> simp_all <;> (repeat' split) <;> omega

/-! ### generic list lemmas -/

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro hp a ha b hb hab
    rw [List.pairwise_cons] at hp
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hp.1 b hb
    · exact hs _ _ (hp.1 a ha)
    · exact ih hp.2 a ha b hb hab

theorem len_le_one {α : Type} (R : α → α → Prop) (l : List α) (hp : l.Pairwise R)
    (h : ∀ a ∈ l, ∀ b ∈ l, ¬ R a b) : l.length ≤ 1 := by
  match l, hp with
  | [], _ => simp
  | [_], _ => simp
  | a :: b :: l, hp =>
    rw [List.pairwise_cons] at hp
    exact absurd (hp.1 b (by simp)) (h a (by simp) b (by simp))

theorem cnt_split {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (N : Nat) :
    (l.filter (fun a => p a && decide (f a < N + 1))).length
      = (l.filter (fun a => p a && decide (f a < N))).length
        + (l.filter (fun a => p a && decide (f a = N))).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h1 : p x = true
    · rcases Nat.lt_trichotomy (f x) N with h | h | h
      · have h' : f x < N + 1 := by omega
        have h3 : ¬ f x = N := by omega
        simp [List.filter_cons, h1, h, h', h3]; omega
      · have h' : ¬ f x < N := by omega
        have h'' : f x < N + 1 := by omega
        simp [List.filter_cons, h1, h, h', h'']; omega
      · have h' : ¬ f x < N := by omega
        have h'' : ¬ f x < N + 1 := by omega
        have h3 : ¬ f x = N := by omega
        simp [List.filter_cons, h1, h', h'', h3]; omega
    · simp [List.filter_cons, h1]; omega

theorem le_sum_of_mem {α : Type} (l : List α) (f : α → Nat) (a : α) (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem sum_excl {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (h : l.Pairwise (fun x y => ¬ (P x ∧ P y))) :
    (l.map (fun x => if P x then 1 else 0)).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : P x
    · have : (l.map (fun x => if P x then 1 else 0)).sum = 0 := by
        have : ∀ y ∈ l, (if P y then 1 else 0) = 0 := by
          intro y hy
          have := h.1 y hy
          simp [hx] at this
          simp [this]
        clear h ih
        induction l with
        | nil => simp
        | cons y l ih2 =>
          simp only [List.map_cons, List.sum_cons]
          rw [this y (by simp), ih2 (fun z hz => this z (by simp [hz]))]
      simp [hx, this]
    · have := ih h.2
      simp [hx, this]


/-! ### counters -/

noncomputable def cnt (E : Nat → Prop) (t : Nat) : Nat :=
  if (∃ s, s + 1 = t ∧ E s) then 2 else if (∃ s, s + 2 = t ∧ E s) then 1 else 0

theorem cnt_le (E : Nat → Prop) (t : Nat) : cnt E t ≤ 2 := by
  unfold cnt; split <;> (try split) <;> omega

theorem cnt_succ_ev (E : Nat → Prop) (t : Nat) (h : E t) : cnt E (t + 1) = 2 := by
  unfold cnt; rw [if_pos ⟨t, rfl, h⟩]

theorem cnt_succ_no (E : Nat → Prop) (t : Nat) (h : ¬ E t) : cnt E (t + 1) = cnt E t - 1 := by
  have e1 : (∃ s, s + 1 = t + 1 ∧ E s) ↔ False :=
    ⟨fun ⟨s, h1, h2⟩ => h (by have : s = t := by omega
                              subst this; exact h2), False.elim⟩
  have e2 : (∃ s, s + 2 = t + 1 ∧ E s) ↔ (∃ s, s + 1 = t ∧ E s) :=
    ⟨fun ⟨s, h1, h2⟩ => ⟨s, by omega, h2⟩, fun ⟨s, h1, h2⟩ => ⟨s, by omega, h2⟩⟩
  unfold cnt
  rw [if_neg (fun h' => e1.1 h')]
  by_cases hA : ∃ s, s + 1 = t ∧ E s
  · have hB : ∃ s, s + 2 = t + 1 ∧ E s := e2.2 hA
    simp [hA, hB]
  · have hB : ¬ ∃ s, s + 2 = t + 1 ∧ E s := fun h' => hA (e2.1 h')
    simp [hA, hB]
    split <;> omega

theorem cnt_zero (E : Nat → Prop) (hsp : ∀ s s', E s → E s' → s < s' → s + 3 ≤ s')
    (t : Nat) (hE : E t) : cnt E t = 0 := by
  unfold cnt
  have n1 : ¬ ∃ s, s + 1 = t ∧ E s := fun ⟨s, h1, h2⟩ => by
    have := hsp s t h2 hE (by omega); omega
  have n2 : ¬ ∃ s, s + 2 = t ∧ E s := fun ⟨s, h1, h2⟩ => by
    have := hsp s t h2 hE (by omega); omega
  rw [if_neg n1, if_neg n2]

/-! ### trace events -/

section
variable (T : GeomTrace)

def Ev (b : Fin T.C) (t : Nat) : Prop := ∃ a ∈ T.acts, a.time = t ∧ a.involves b = true
def Mv (b : Fin T.C) (t : Nat) : Prop := T.pos b (t + 1) ≠ T.pos b t
def Ac (q : Fin T.C) (t : Nat) : Prop := ∃ a ∈ T.acts, a.time = t ∧ a.pusher = q
def Rt (q : Fin T.C) (t : Nat) : Prop := ∃ a ∈ T.acts, a.pusher = q ∧ T.retr a = t
def Ex (q : Fin T.C) (t : Nat) : Prop := ∃ a ∈ T.acts, a.pusher = q ∧ a.time < t ∧ t ≤ T.retr a

theorem ev_space (b : Fin T.C) (s s' : Nat) : Ev T b s → Ev T b s' → s < s' → s + 3 ≤ s' := by
  rintro ⟨a, ha, rfl, hb⟩ ⟨a', ha', rfl, hb'⟩ hlt
  have hne : a ≠ a' := fun e => by subst e; omega
  have := pw_forall (R := fun a a' : Act T.C => ∀ b, a.involves b = true → a'.involves b = true →
      a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time)
    (fun a b h x h1 h2 => (h x h2 h1).symm) _ (busy_pairwise T.toPushTrace) a ha a' ha' hne b hb hb'
  omega

theorem mv_add (b : Fin T.C) (t : Nat) (h : Mv T b t) : T.pos b (t + 1) = (T.pos b t).add ex := by
  rcases T.stepX b t with h1 | h1
  · exact absurd h1 h
  · exact h1

theorem add_ex_ne (v : V3) : v.add ex ≠ v := by
  intro h; cases v; simp [V3.add, ex] at h; omega

theorem px (b : Fin T.C) (t : Nat) :
    (T.pos b (t + 1)).x = (T.pos b t).x + (if Mv T b t then 1 else 0) ∧
    (T.pos b (t + 1)).y = (T.pos b t).y ∧ (T.pos b (t + 1)).z = (T.pos b t).z := by
  by_cases h : Mv T b t
  · rw [mv_add T b t h]; simp [h, V3.add, ex]
  · have h' : T.pos b (t + 1) = T.pos b t := not_not.1 h
    rw [h']; simp [h]

theorem mv_push (b : Fin T.C) (t : Nat) (h : Mv T b t) :
    ∃ a ∈ T.acts, a.time = t ∧ a.pushed.contains b = true := by
  have h1 := T.move b t
  rw [mv_add T b t h] at h1
  have e : (((T.pos b t).add ex).sub (T.pos b t)).norm1 = 1 := by
    cases (T.pos b t); simp [V3.add, V3.sub, ex, V3.norm1]; omega
  rw [e] at h1
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (by omega : 0 < (T.acts.filter
    (fun a => a.time == t && a.pushed.contains b)).length)
  rw [List.mem_filter] at ha
  simp at ha
  exact ⟨a, ha.1, ha.2.1, by simp [ha.2.2]⟩

theorem mv_ev (b : Fin T.C) (t : Nat) (h : Mv T b t) : Ev T b t := by
  obtain ⟨a, ha, h1, h2⟩ := mv_push T b t h
  have h2' : b ∈ a.pushed := by simpa using h2
  exact ⟨a, ha, h1, by simp [Act.involves, h2']⟩

theorem ac_ev (q : Fin T.C) (t : Nat) (h : Ac T q t) : Ev T q t := by
  obtain ⟨a, ha, h1, h2⟩ := h
  exact ⟨a, ha, h1, by simp [Act.involves, h2]⟩

theorem ev_cases (q : Fin T.C) (t : Nat) (h : Ev T q t) : Ac T q t ∨ Mv T q t := by
  obtain ⟨a, ha, h1, h2⟩ := h
  simp [Act.involves] at h2
  rcases h2 with h2 | h2
  · exact Or.inl ⟨a, ha, h1, h2⟩
  · right
    have := T.pushMove a ha q (by simpa using h2)
    rw [h1] at this
    intro e
    rw [this] at e
    exact add_ex_ne _ e

theorem busy_forall (a : Act T.C) (ha : a ∈ T.acts) (a' : Act T.C) (ha' : a' ∈ T.acts) (hne : a ≠ a')
    (b : Fin T.C) (h1 : a.involves b = true) (h2 : a'.involves b = true) :
    a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time :=
  pw_forall (R := fun a a' : Act T.C => ∀ b, a.involves b = true → a'.involves b = true →
      a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time)
    (fun a b h x h1 h2 => (h x h2 h1).symm) _ (busy_pairwise T.toPushTrace) a ha a' ha' hne b h1 h2

theorem disj_forall (a : Act T.C) (ha : a ∈ T.acts) (a' : Act T.C) (ha' : a' ∈ T.acts) (hne : a ≠ a')
    (hp : a.pusher = a'.pusher) : T.retr a < a'.time ∨ T.retr a' < a.time :=
  pw_forall (R := fun a a' : Act T.C => a.pusher = a'.pusher → T.retr a < a'.time ∨ T.retr a' < a.time)
    (fun a b h hp => (h hp.symm).symm) _ T.disj a ha a' ha' hne hp

variable (q : Fin T.C)

theorem ac_not_ex (t : Nat) (h : Ac T q t) : ¬ Ex T q t := by
  rintro ⟨a', ha', hp', hlt, hle⟩
  obtain ⟨a, ha, h1, h2⟩ := h
  have hne : a ≠ a' := fun e => by subst e; omega
  have := disj_forall T a ha a' ha' hne (h2.trans hp'.symm)
  have := T.retr_ge a ha
  omega

theorem rt_cases (t : Nat) (h : Rt T q t) : Ac T q t ∨ Ex T q t := by
  obtain ⟨a, ha, hp, hr⟩ := h
  have := T.retr_ge a ha
  by_cases e : a.time = t
  · exact Or.inl ⟨a, ha, e, hp⟩
  · exact Or.inr ⟨a, ha, hp, by omega, by omega⟩

theorem ex_succ (t : Nat) : Ex T q (t + 1) ↔ (Ac T q t ∨ Ex T q t) ∧ ¬ Rt T q t := by
  constructor
  · rintro ⟨a', ha', hp', hlt, hle⟩
    refine ⟨?_, ?_⟩
    · by_cases e : a'.time = t
      · exact Or.inl ⟨a', ha', e, hp'⟩
      · exact Or.inr ⟨a', ha', hp', by omega, by omega⟩
    · rintro ⟨a, ha, hp, hr⟩
      have hne : a ≠ a' := fun e => by subst e; omega
      have := disj_forall T a ha a' ha' hne (hp.trans hp'.symm)
      have := T.retr_ge a ha
      omega
  · rintro ⟨h | h, hr⟩
    · obtain ⟨a, ha, h1, h2⟩ := h
      have := T.retr_ge a ha
      refine ⟨a, ha, h2, by omega, ?_⟩
      by_cases hc : t + 1 ≤ T.retr a
      · exact hc
      · exact absurd ⟨a, ha, h2, by omega⟩ hr
    · obtain ⟨a, ha, h2, h1, h3⟩ := h
      refine ⟨a, ha, h2, by omega, ?_⟩
      by_cases hc : t + 1 ≤ T.retr a
      · exact hc
      · exact absurd ⟨a, ha, h2, by omega⟩ hr

theorem mv_not_ex (t : Nat) (h : Mv T q t) : ¬ Ex T q t := by
  rintro ⟨a, ha, hp, hlt, hle⟩
  have := T.F1 a ha t (by omega) (by omega)
  rw [hp] at this
  exact h this

theorem mv_imm (t : Nat) (h : Mv T q t) : cnt (Rt T q) t = 0 := by
  unfold cnt
  have n1 : ∀ k, k = 1 ∨ k = 2 → ¬ ∃ s, s + k = t ∧ Rt T q s := by
    rintro k hk ⟨s, h1, a, ha, hp, hr⟩
    have := T.retr_ge a ha
    have := T.F1 a ha t (by omega) (by omega)
    rw [hp] at this
    exact h this
  rw [if_neg (n1 1 (Or.inl rfl)), if_neg (n1 2 (Or.inr rfl))]

theorem ac_not_mv (t : Nat) (h : Ac T q t) (h' : Mv T q t) : False := by
  obtain ⟨a, ha, h1, h2⟩ := h
  obtain ⟨a', ha', h1', h2'⟩ := mv_push T q t h'
  have hne : a ≠ a' := by
    intro e; subst e
    have := (T.limit a ha).2.2
    rw [h2] at this
    exact this (by simpa using h2')
  have := busy_forall T a ha a' ha' hne q (by simp [Act.involves, h2])
    (by have : q ∈ a'.pushed := by simpa using h2'
        simp [Act.involves, this])
  omega

end

/-! ### the row -/

section
variable (T : GeomTrace) (X : Fin T.C) (ρ : Int × Int)

noncomputable def xtf (t : Nat) : Nat := cnt (Mv T X) t
noncomputable def invf (q : Fin T.C) (t : Nat) : Nat := cnt (Ev T q) t
noncomputable def immf (q : Fin T.C) (t : Nat) : Nat := cnt (Rt T q) t
def ux (q : Fin T.C) (t : Nat) : Int := (T.pos q t).x - (T.pos X t).x

def ci (q : Fin T.C) (t : Nat) : Prop :=
  ∃ a ∈ T.acts, T.att a = true ∧ T.cutter a = X ∧ T.rowOf a = ρ ∧ a.pusher = q ∧ T.cutT a = t

theorem ux_succ (q : Fin T.C) (t : Nat) :
    ux T X q (t + 1) = ux T X q t + (if Mv T q t then 1 else 0) - (if Mv T X t then 1 else 0) := by
  unfold ux
  have := (px T q t).1
  have := (px T X t).1
  omega

theorem mvX_space (s s' : Nat) : Mv T X s → Mv T X s' → s < s' → s + 3 ≤ s' :=
  fun h h' => ev_space T X s s' (mv_ev T X s h) (mv_ev T X s' h')

theorem offs_eq (o : V3) (ρ : Int × Int) (hρ : ρ ∈ singleRows) (ho : o ∈ N0) (h : (o.y, o.z) = ρ) :
    o = ⟨0, ρ.1, ρ.2⟩ := by
  subst h
  revert hρ
  simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ci_facts (hρ : ρ ∈ singleRows) (q : Fin T.C) (t : Nat) (h : ci T X ρ q t) :
    Mv T X t ∧ ux T X q t = 0 ∧ (Ac T q t ∨ Ex T q t) ∧
      (T.pos X t).y = (T.pos q t).y + ρ.1 ∧ (T.pos X t).z = (T.pos q t).z + ρ.2 := by
  obtain ⟨a, ha, hatt, hc, hr, hp, ht⟩ := h
  obtain ⟨hnp, ho, h1, h2, h3, h4⟩ := T.F2 a ha hatt
  have hoe : T.offs a = ⟨0, ρ.1, ρ.2⟩ := offs_eq _ ρ hρ ho (by rw [← hr]; rfl)
  rw [hc, hp, ht, hoe] at h3
  rw [hc, ht] at h4
  rw [ht] at h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [h4] at e
    exact add_ex_ne _ e
  · unfold ux; rw [h3]; simp [V3.add]
  · have := T.retr_ge a ha
    by_cases e : a.time = t
    · exact Or.inl ⟨a, ha, e, hp⟩
    · exact Or.inr ⟨a, ha, hp, by omega, by omega⟩
  · rw [h3]; simp [V3.add]
  · rw [h3]; simp [V3.add]

theorem piston_ineq (hρ : ρ ∈ singleRows) (q : Fin T.C) (t : Nat) :
    psi (xtf T X (t + 1)) (invf T q (t + 1)) (immf T q (t + 1)) (ux T X q (t + 1)) (Ex T q (t + 1))
      + (if ci T X ρ q t then 3 else 0)
    ≤ psi (xtf T X t) (invf T q t) (immf T q t) (ux T X q t) (Ex T q t)
      + need (xtf T X t) (ux T X q t) (Mv T X t) (Mv T q t) := by
  rw [ux_succ]
  apply step_ineq (xt := xtf T X t) (inv := invf T q t) (imm := immf T q t)
    (ext := Ex T q t) (ext' := Ex T q (t + 1)) (xm := Mv T X t) (qm := Mv T q t) (act := Ac T q t)
    (ret := Rt T q t)
  · exact cnt_le _ _
  · exact cnt_le _ _
  · exact cnt_le _ _
  · intro h; exact cnt_zero (Mv T X) (mvX_space T X) t h
  · by_cases h : Mv T X t
    · simp only [xtf, if_pos h]; exact cnt_succ_ev _ _ h
    · simp only [xtf, if_neg h]; exact cnt_succ_no _ _ h
  · intro h
    exact cnt_zero (Ev T q) (ev_space T q) t (by
      rcases h with h | h
      · exact ac_ev T q t h
      · exact mv_ev T q t h)
  · have hI : Ev T q t ↔ (Ac T q t ∨ Mv T q t) :=
      ⟨ev_cases T q t, fun h => by rcases h with h | h; exact ac_ev T q t h; exact mv_ev T q t h⟩
    by_cases h : Ac T q t ∨ Mv T q t
    · simp only [invf, if_pos h]; exact cnt_succ_ev _ _ (hI.2 h)
    · simp only [invf, if_neg h]; exact cnt_succ_no _ _ (fun e => h (hI.1 e))
  · exact fun h => ac_not_mv T q t h.1 h.2
  · intro h; exact ⟨mv_not_ex T q t h, mv_imm T q t h⟩
  · exact ac_not_ex T q t
  · exact rt_cases T q t
  · by_cases h : Rt T q t
    · simp only [immf, if_pos h]; exact cnt_succ_ev _ _ h
    · simp only [immf, if_neg h]; exact cnt_succ_no _ _ h
  · exact ex_succ T q t
  · intro h
    obtain ⟨a, b, c, _⟩ := ci_facts T X ρ hρ q t h
    exact ⟨a, b, c⟩

noncomputable def Qs : List (Fin T.C) :=
  (List.finRange T.C).filter (fun q => T.isPiston q &&
    decide ((T.pos q 0).y = (T.pos X 0).y - ρ.1 ∧ (T.pos q 0).z = (T.pos X 0).z - ρ.2))

theorem Qs_nodup : (Qs T X ρ).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)

theorem Qs_len : (Qs T X ρ).length ≤ T.C := by
  unfold Qs
  calc _ ≤ (List.finRange T.C).length := List.length_filter_le _ _
    _ = T.C := List.length_finRange

theorem yz_const (b : Fin T.C) (t : Nat) :
    (T.pos b t).y = (T.pos b 0).y ∧ (T.pos b t).z = (T.pos b 0).z := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih => have := px T b t; exact ⟨this.2.1.trans ih.1, this.2.2.trans ih.2⟩

theorem row_t (q : Fin T.C) (hq : q ∈ Qs T X ρ) (t : Nat) :
    (T.pos q t).y = (T.pos X t).y - ρ.1 ∧ (T.pos q t).z = (T.pos X t).z - ρ.2 := by
  simp only [Qs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
  have h1 := yz_const T q t
  have h2 := yz_const T X t
  have := hq.2.2
  omega

theorem v3_ext (a b : V3) (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

theorem ux_ne (q q' : Fin T.C) (hq : q ∈ Qs T X ρ) (hq' : q' ∈ Qs T X ρ) (h : q ≠ q') (t : Nat) :
    ux T X q t ≠ ux T X q' t := by
  intro e
  apply h
  apply T.inj t
  have a1 := row_t T X ρ q hq t
  have a2 := row_t T X ρ q' hq' t
  unfold ux at e
  exact v3_ext _ _ (by omega) (by omega) (by omega)

noncomputable def Psi (t : Nat) : Nat :=
  ((Qs T X ρ).map (fun q => psi (xtf T X t) (invf T q t) (immf T q t) (ux T X q t) (Ex T q t))).sum

theorem excl (t : Nat) (q q' : Fin T.C) (hq : q ∈ Qs T X ρ) (hq' : q' ∈ Qs T X ρ) (h : q ≠ q') :
    ¬ ((xtf T X t = 0 ∧ ¬ Mv T X t ∧ ((ux T X q t = 0 ∧ ¬ Mv T q t) ∨ (ux T X q t = -1 ∧ Mv T q t))) ∧
       (xtf T X t = 0 ∧ ¬ Mv T X t ∧ ((ux T X q' t = 0 ∧ ¬ Mv T q' t) ∨ (ux T X q' t = -1 ∧ Mv T q' t)))) := by
  rintro ⟨⟨_, hx, h1⟩, ⟨_, _, h2⟩⟩
  have n1 := ux_ne T X ρ q q' hq hq' h t
  have n2 := ux_ne T X ρ q q' hq hq' h (t + 1)
  have e1 := ux_succ T X q t
  have e2 := ux_succ T X q' t
  simp only [if_neg hx] at e1 e2
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    simp only [b1, b2, if_true, if_false] at e1 e2 <;> omega

theorem sum_step (hρ : ρ ∈ singleRows) (t : Nat) :
    Psi T X ρ (t + 1) + 3 * ((Qs T X ρ).map (fun q => if ci T X ρ q t then 1 else 0)).sum
      ≤ Psi T X ρ t + (if xtf T X t = 0 ∧ ¬ Mv T X t then 1 else 0) := by
  have hle := sum_map_le' (Qs T X ρ)
    (fun q => psi (xtf T X (t + 1)) (invf T q (t + 1)) (immf T q (t + 1)) (ux T X q (t + 1)) (Ex T q (t + 1))
      + 3 * (if ci T X ρ q t then 1 else 0))
    (fun q => psi (xtf T X t) (invf T q t) (immf T q t) (ux T X q t) (Ex T q t)
      + need (xtf T X t) (ux T X q t) (Mv T X t) (Mv T q t))
    (fun q _ => by
      have := piston_ineq T X ρ hρ q t
      by_cases h : ci T X ρ q t <;> simp [h] at this ⊢ <;> omega)
  rw [sum_map_add', sum_map_add', sum_map_mul'] at hle
  have hex : ((Qs T X ρ).map (fun q => need (xtf T X t) (ux T X q t) (Mv T X t) (Mv T q t))).sum
      ≤ (if xtf T X t = 0 ∧ ¬ Mv T X t then 1 else 0) := by
    have e : ∀ q, need (xtf T X t) (ux T X q t) (Mv T X t) (Mv T q t) =
        (if (xtf T X t = 0 ∧ ¬ Mv T X t ∧ ((ux T X q t = 0 ∧ ¬ Mv T q t) ∨ (ux T X q t = -1 ∧ Mv T q t)))
          then 1 else 0) := fun q => rfl
    by_cases hs : xtf T X t = 0 ∧ ¬ Mv T X t
    · rw [if_pos hs]
      simp only [e]
      exact sum_excl (Qs T X ρ)
        (fun q => xtf T X t = 0 ∧ ¬ Mv T X t ∧ ((ux T X q t = 0 ∧ ¬ Mv T q t) ∨ (ux T X q t = -1 ∧ Mv T q t)))
        (List.Pairwise.imp_of_mem (fun {a b} ha hb hne => excl T X ρ t a b ha hb hne) (Qs_nodup T X ρ))
    · rw [if_neg hs]
      have : ∀ q ∈ Qs T X ρ, need (xtf T X t) (ux T X q t) (Mv T X t) (Mv T q t) ≤ 0 := by
        intro q _
        unfold need
        rw [if_neg]
        · exact Nat.le_refl 0
        intro h; exact hs ⟨h.1, h.2.1⟩
      have h0 := sum_map_le_const (Qs T X ρ) _ 0 this
      omega
  unfold Psi
  omega

def cutCnt (t : Nat) : Nat :=
  (T.acts.filter (fun a => T.att a && decide (T.cutter a = X) && decide (T.rowOf a = ρ)
    && decide (T.cutT a = t))).length

def pushCnt (t : Nat) : Nat :=
  (T.acts.filter (fun a => a.pushed.contains X && decide (a.time = t))).length

theorem cut_pusher_eq (hρ : ρ ∈ singleRows) (t : Nat) (a b : Act T.C) (ha : a ∈ T.acts) (hb : b ∈ T.acts)
    (h1 : T.att a = true) (h2 : T.att b = true) (c1 : T.cutter a = X) (c2 : T.cutter b = X)
    (r1 : T.rowOf a = ρ) (r2 : T.rowOf b = ρ) (t1 : T.cutT a = t) (t2 : T.cutT b = t) :
    a.pusher = b.pusher := by
  obtain ⟨_, o1, _, _, e1, _⟩ := T.F2 a ha h1
  obtain ⟨_, o2, _, _, e2, _⟩ := T.F2 b hb h2
  have f1 := offs_eq _ ρ hρ o1 (by rw [← r1]; rfl)
  have f2 := offs_eq _ ρ hρ o2 (by rw [← r2]; rfl)
  rw [c1, t1, f1] at e1
  rw [c2, t2, f2] at e2
  have : T.pos a.pusher t = T.pos b.pusher t := by
    have := e1.symm.trans e2
    simp only [V3.add] at this
    have hh := congrArg V3.x this
    have hy := congrArg V3.y this
    have hz := congrArg V3.z this
    simp at hh hy hz
    exact v3_ext _ _ hh hy hz
  exact T.inj t _ _ this

theorem cutCnt_le_one (hρ : ρ ∈ singleRows) (t : Nat) : cutCnt T X ρ t ≤ 1 := by
  unfold cutCnt
  apply len_le_one (fun a b : Act T.C => a.pusher = b.pusher → T.retr a < b.time ∨ T.retr b < a.time)
  · exact List.Pairwise.sublist List.filter_sublist T.disj
  · intro a ha b hb hR
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    have heq := cut_pusher_eq T X ρ hρ t a b ha.1 hb.1 ha.2.1.1.1 hb.2.1.1.1 ha.2.1.1.2 hb.2.1.1.2
      ha.2.1.2 hb.2.1.2 ha.2.2 hb.2.2
    obtain ⟨_, _, a1, a2, _⟩ := T.F2 a ha.1 ha.2.1.1.1
    obtain ⟨_, _, b1, b2, _⟩ := T.F2 b hb.1 hb.2.1.1.1
    have := hR heq
    rw [ha.2.2] at a1 a2
    rw [hb.2.2] at b1 b2
    omega

theorem cutCnt_pos (hρ : ρ ∈ singleRows) (t : Nat) (h : 1 ≤ cutCnt T X ρ t) :
    Mv T X t ∧ ∃ q ∈ Qs T X ρ, ci T X ρ q t := by
  unfold cutCnt at h
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos h
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hci : ci T X ρ a.pusher t := ⟨a, ha.1, ha.2.1.1.1, ha.2.1.1.2, ha.2.1.2, rfl, ha.2.2⟩
  obtain ⟨hm, _, _, hy, hz⟩ := ci_facts T X ρ hρ a.pusher t hci
  refine ⟨hm, a.pusher, ?_, hci⟩
  have h1 := yz_const T a.pusher t
  have h2 := yz_const T X t
  simp only [Qs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨List.mem_finRange _, T.pusherPiston a ha.1, by omega, by omega⟩

theorem three_cut_le (hρ : ρ ∈ singleRows) (t : Nat) :
    3 * cutCnt T X ρ t ≤ 3 * ((Qs T X ρ).map (fun q => if ci T X ρ q t then 1 else 0)).sum := by
  have h1 := cutCnt_le_one T X ρ hρ t
  by_cases h : cutCnt T X ρ t = 0
  · omega
  · obtain ⟨_, q, hq, hc⟩ := cutCnt_pos T X ρ hρ t (by omega)
    have := le_sum_of_mem (Qs T X ρ) (fun q => if ci T X ρ q t then 1 else 0) q hq
    simp only [hc, if_true] at this
    omega

theorem pushCnt_le_one (t : Nat) : pushCnt T X t ≤ 1 := by
  unfold pushCnt
  apply len_le_one (fun a b : Act T.C => ∀ b', a.involves b' = true → b.involves b' = true →
      a.time + 3 ≤ b.time ∨ b.time + 3 ≤ a.time)
  · exact List.Pairwise.sublist List.filter_sublist (busy_pairwise T.toPushTrace)
  · intro a ha b hb hR
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    have ha' : X ∈ a.pushed := by simpa using ha.2.1
    have hb' : X ∈ b.pushed := by simpa using hb.2.1
    have := hR X (by simp [Act.involves, ha']) (by simp [Act.involves, hb'])
    omega

theorem pushCnt_mv (t : Nat) (h : 1 ≤ pushCnt T X t) : Mv T X t := by
  unfold pushCnt at h
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos h
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha
  have := T.pushMove a ha.1 X ha.2.1
  rw [ha.2.2] at this
  intro e
  rw [this] at e
  exact add_ex_ne _ e

theorem xtf_succ_mv (t : Nat) (h : Mv T X t) : xtf T X (t + 1) = 2 := cnt_succ_ev _ _ h
theorem xtf_succ_no (t : Nat) (h : ¬ Mv T X t) : xtf T X (t + 1) = xtf T X t - 1 := cnt_succ_no _ _ h

theorem tick (hρ : ρ ∈ singleRows) (t : Nat) :
    (3 * cutCnt T X ρ t + 3 * pushCnt T X t : Int) + (Psi T X ρ (t + 1) : Int) - (xtf T X (t + 1) : Int)
      ≤ 1 + (Psi T X ρ t : Int) - (xtf T X t : Int) := by
  have hs := sum_step T X ρ hρ t
  have h3 := three_cut_le T X ρ hρ t
  have hc1 := cutCnt_le_one T X ρ hρ t
  have hp1 := pushCnt_le_one T X t
  have hxle : xtf T X t ≤ 2 := cnt_le _ _
  by_cases hm : Mv T X t
  · have hx0 : xtf T X t = 0 := cnt_zero (Mv T X) (mvX_space T X) t hm
    have h2 := xtf_succ_mv T X t hm
    simp only [hm, not_true_eq_false, and_false, if_false] at hs
    omega
  · have h2 := xtf_succ_no T X t hm
    have hc0 : cutCnt T X ρ t = 0 := by
      by_cases h : 1 ≤ cutCnt T X ρ t
      · exact absurd (cutCnt_pos T X ρ hρ t h).1 hm
      · omega
    have hp0 : pushCnt T X t = 0 := by
      by_cases h : 1 ≤ pushCnt T X t
      · exact absurd (pushCnt_mv T X t h) hm
      · omega
    simp only [hm, not_false_eq_true, and_true] at hs
    by_cases hx : xtf T X t = 0
    · simp only [hx, if_true] at hs
      omega
    · simp only [hx, if_false] at hs
      omega

def cutsP (N : Nat) : Nat :=
  (T.acts.filter (fun a => T.att a && decide (T.cutter a = X) && decide (T.rowOf a = ρ)
    && decide (T.cutT a < N))).length

def pushesN (N : Nat) : Nat :=
  (T.acts.filter (fun a => a.pushed.contains X && decide (a.time < N))).length

theorem cutsP_succ (N : Nat) : cutsP T X ρ (N + 1) = cutsP T X ρ N + cutCnt T X ρ N :=
  cnt_split T.acts (fun a => T.att a && decide (T.cutter a = X) && decide (T.rowOf a = ρ)) T.cutT N

theorem pushesN_succ (N : Nat) : pushesN T X (N + 1) = pushesN T X N + pushCnt T X N :=
  cnt_split T.acts (fun a => a.pushed.contains X) (fun a => a.time) N

theorem xtf_zero : xtf T X 0 = 0 := by
  unfold xtf cnt
  have n1 : ¬ ∃ s, s + 1 = 0 ∧ Mv T X s := fun ⟨s, h, _⟩ => by omega
  have n2 : ¬ ∃ s, s + 2 = 0 ∧ Mv T X s := fun ⟨s, h, _⟩ => by omega
  rw [if_neg n1, if_neg n2]

theorem Psi_le (t : Nat) : Psi T X ρ t ≤ 3 * T.C := by
  unfold Psi
  have h := sum_map_le_const (Qs T X ρ)
    (fun q => psi (xtf T X t) (invf T q t) (immf T q t) (ux T X q t) (Ex T q t)) 3
    (fun q _ => psi_le _ _ _ _ _ (cnt_le _ _))
  have := Qs_len T X ρ
  have h2 : (Qs T X ρ).length * 3 ≤ T.C * 3 := Nat.mul_le_mul_right 3 this
  omega

theorem tele (hρ : ρ ∈ singleRows) (N : Nat) :
    (3 * cutsP T X ρ N + 3 * pushesN T X N : Int) + (Psi T X ρ N : Int) - (xtf T X N : Int)
      ≤ (N : Int) + (Psi T X ρ 0 : Int) - (xtf T X 0 : Int) := by
  induction N with
  | zero =>
    have e1 : cutsP T X ρ 0 = 0 := by simp [cutsP]
    have e2 : pushesN T X 0 = 0 := by simp [pushesN]
    simp [e1, e2]
  | succ N ih =>
    have := tick T X ρ hρ N
    rw [cutsP_succ, pushesN_succ]
    push_cast
    omega

theorem filter_le_filter {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hx := h x (List.mem_cons_self ..)
    by_cases hp : p x = true
    · simp [List.filter_cons, hp, hx]; omega
    · by_cases hq : q x = true
      · simp [List.filter_cons, hp, hq]; omega
      · simp [List.filter_cons, hp, hq]; omega

theorem cuts_le (N : Nat) : T.cuts X ρ N ≤ cutsP T X ρ N + T.C := by
  -- the list of acts before N with cutter X, row ρ, attributed
  obtain ⟨L1, hL1⟩ : ∃ L, L = T.acts.filter (fun a => T.att a && decide (T.cutter a = X) && decide (T.rowOf a = ρ)
    && decide (a.time < N)) := ⟨_, rfl⟩
  have e : T.cuts X ρ N = L1.length := by
    rw [hL1]
    unfold GeomTrace.cuts GeomTrace.cutA GeomTrace.attA GeomTrace.AN Apref
    simp only [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro a _
    cases T.att a <;> cases decide (T.cutter a = X) <;> cases decide (T.rowOf a = ρ) <;>
      cases decide (a.time < N) <;> rfl
  rw [e]
  have hsplit := len_split (fun a : Act T.C => decide (T.cutT a < N)) L1
  have h1 : (L1.filter (fun a => decide (T.cutT a < N))).length ≤ cutsP T X ρ N := by
    unfold cutsP
    rw [hL1, List.filter_filter]
    apply filter_le_filter
    intro a ha h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨_, _, h1, h2, _⟩ := T.F2 a ha h.2.1.1.1
    exact ⟨⟨h.2.1.1, h.2.1.2⟩, h.1⟩
  have h2 : (L1.filter (fun a => !decide (T.cutT a < N))).length ≤ T.C := by
    obtain ⟨L2, hL2⟩ : ∃ L, L = L1.filter (fun a => !decide (T.cutT a < N)) := ⟨_, rfl⟩
    rw [← hL2]
    have hsub : L2.Sublist T.acts := by
      rw [hL2, hL1]; exact (List.filter_sublist).trans List.filter_sublist
    have hpw : L2.Pairwise (fun a b : Act T.C => a.pusher.val ≠ b.pusher.val) := by
      refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist hsub T.disj)
      intro a b ha hb hR hne
      have hne' : a.pusher = b.pusher := Fin.ext hne
      have hh := hR hne'
      rw [hL2, hL1] at ha hb
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at ha hb
      have := T.F2 a ha.1.1 ha.1.2.1.1.1 |>.2.2.2.1
      have := T.F2 b hb.1.1 hb.1.2.1.1.1 |>.2.2.2.1
      omega
    have hnd : (L2.map (fun a => a.pusher.val)).Nodup := List.pairwise_map.2 hpw
    have := nodup_len T.C _ hnd (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
      exact a.pusher.isLt)
    simpa using this
  have hc : cutsP T X ρ N ≤ cutsP T X ρ N := Nat.le_refl _
  omega

end

/-- Row bound for single rows (cuts <= slack/3 + O(C)). -/
theorem _root_.UM.Myren.rowBoundSingle : RowBoundSingle := by
  intro T X ρ N _ hρ
  have h := tele T X ρ hρ N
  have h0 := xtf_zero T X
  have hP0 := Psi_le T X ρ 0
  have hxN : xtf T X N ≤ 2 := cnt_le _ _
  have hc := cuts_le T X ρ N
  have hp : T.pushes X N = pushesN T X N := by
    unfold GeomTrace.pushes pushesN GeomTrace.AN Apref
    simp only [List.filter_filter]
  unfold rowK
  omega

end RowSingle
end UM.Myren
