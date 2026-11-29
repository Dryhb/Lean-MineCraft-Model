/-
  UM.Speed.RearLemmas : pure view-level combinatorics of `rearSum` / `rearCnt` (DefsR).
  Everything is in namespace UM.Speed.Rear (no clash with SlimeFreeB).
    R0 `rear_congr`   : rear data only depends on the real set on the cover.
    R1 `ray_push`     : a straight ray T = x+e .. x+k e is pushed by e (e along d): rear sum does not rise.
    R2 `single_move`  : one block x moves to x.rel e: rear sum rises by <= 1, rear count equal.
    R3 `loss_quiet`   : real set only shrinks and the count is kept => rear data equal.
    R4 `rear_shift`   : shifted view by k*step d: rearCnt equal, rearSum rises by rearCnt * k.
-/
import UM.Speed.DefsR
import UM.Speed.Reduce

namespace UM.Speed.Rear
open UM UM.Speed

/-! ## directions and rows -/

theorem axis_cases {d e : Dir} (h : e.axis = d.axis) : e = d ∨ e = d.opp := by
  cases d <;> cases e <;> simp [Dir.axis, Dir.opp] at h ⊢

theorem dotD_rel (d : Dir) (p : Pos) (i : Int) : dotD d (p.rel d i) = dotD d p + i := by
  cases d <;> cases p <;> simp [dotD, Pos.rel, Dir.step] <;> omega

theorem dotD_rel_opp (d : Dir) (p : Pos) (i : Int) : dotD d (p.rel d.opp i) = dotD d p - i := by
  cases d <;> cases p <;> simp [dotD, Pos.rel, Dir.step, Dir.opp] <;> omega

theorem rel_opp_neg (d : Dir) (p : Pos) (i : Int) : p.rel d.opp i = p.rel d (-i) := by
  cases d <;> cases p <;> simp [Pos.rel, Dir.step, Dir.opp]

theorem sameRow_refl (d : Dir) (p : Pos) : sameRow d p p := by
  unfold sameRow dotD Pos.rel
  cases d <;> cases p <;> simp [Dir.step]

theorem sameRow_symm {d : Dir} {p q : Pos} (h : sameRow d p q) : sameRow d q p := by
  unfold sameRow dotD Pos.rel at *
  cases d <;> cases p <;> cases q <;> simp [Dir.step] at h ⊢ <;> omega

theorem sameRow_trans {d : Dir} {p q r : Pos} (h1 : sameRow d p q) (h2 : sameRow d q r) : sameRow d p r := by
  unfold sameRow dotD Pos.rel at *
  cases d <;> cases p <;> cases q <;> cases r <;> simp [Dir.step] at h1 h2 ⊢ <;> omega

theorem eq_of_sameRow {d : Dir} {p q : Pos} (h : sameRow d p q) (hd : dotD d p = dotD d q) : p = q := by
  have : dotD d q - dotD d p = 0 := by omega
  unfold sameRow at h
  rw [this] at h
  rw [h]; cases p; simp [Pos.rel]

theorem sameRow_rel {d e : Dir} (he : e.axis = d.axis) (p : Pos) (i : Int) : sameRow d p (p.rel e i) := by
  unfold sameRow
  rcases axis_cases he with rfl | rfl
  · rw [dotD_rel]; congr 1; omega
  · rw [dotD_rel_opp, rel_opp_neg]; congr 1; omega

/-! ## cover-independent rear cells -/

def rearP (V : View) (d : Dir) (p : Pos) : Prop :=
  V.real p = true ∧ ∀ q, V.real q = true → sameRow d p q → ¬ dotD d q < dotD d p

theorem rearIn_iff {L : List Pos} {V : View} (d : Dir) (hc : ∀ q, V.real q = true → q ∈ L) (p : Pos) :
    rearIn L V d p = true ↔ rearP V d p := by
  unfold rearIn rearP
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨hr, H⟩
    refine ⟨hr, fun q hq hs hlt => ?_⟩
    rcases H q (hc q hq) with (h | h) | h
    · rw [hq] at h; cases h
    · exact h hs
    · exact h hlt
  · rintro ⟨hr, H⟩
    refine ⟨hr, fun q hq => ?_⟩
    by_cases h1 : V.real q = true
    · by_cases h2 : sameRow d p q
      · exact Or.inr (H q h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl (by simpa using h1))

theorem rearP_unique {V : View} {d : Dir} {p p' : Pos} (h : rearP V d p) (h' : rearP V d p')
    (hs : sameRow d p p') : p = p' := by
  have a := h.2 p' h'.1 hs
  have b := h'.2 p h.1 (sameRow_symm hs)
  exact eq_of_sameRow hs (by omega)

theorem exists_min (d : Dir) : ∀ l : List Pos, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, dotD d a ≤ dotD d b := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x l ih =>
    intro _
    by_cases hl : l = []
    · subst hl; exact ⟨x, List.mem_cons_self .., fun b hb => by simp at hb; subst hb; omega⟩
    · obtain ⟨a, ha, hmin⟩ := ih hl
      by_cases hxa : dotD d x ≤ dotD d a
      · refine ⟨x, List.mem_cons_self .., fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · omega
        · have := hmin b hb; omega
      · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · omega
        · exact hmin b hb

theorem exists_rear {L : List Pos} {V : View} (d : Dir) (hc : ∀ q, V.real q = true → q ∈ L) {y : Pos}
    (hy : V.real y = true) : ∃ r, rearP V d r ∧ sameRow d y r := by
  have hne : L.filter (fun q => V.real q && decide (sameRow d y q)) ≠ [] := by
    intro h
    have : y ∈ L.filter (fun q => V.real q && decide (sameRow d y q)) :=
      List.mem_filter.2 ⟨hc y hy, by simp [hy, sameRow_refl]⟩
    rw [h] at this; cases this
  obtain ⟨r, hr, hmin⟩ := exists_min d _ hne
  have hr' := List.mem_filter.1 hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
  refine ⟨r, ⟨hr'.2.1, fun q hq hs hlt => ?_⟩, hr'.2.2⟩
  have hyq := sameRow_trans hr'.2.2 hs
  have := hmin q (List.mem_filter.2 ⟨hc q hq, by simp [hq, hyq]⟩)
  omega

/-! ## sums as indicator sums -/

theorem sum_filter_eq (f : Pos → Bool) (g : Pos → Int) : ∀ L : List Pos,
    ((L.filter f).map g).sum = sumL L (fun p => if f p = true then g p else 0)
  | [] => rfl
  | a :: l => by
    rw [sumL_cons, ← sum_filter_eq f g l]
    by_cases h : f a = true <;> simp [List.filter_cons, h]

theorem len_filter_eq (f : Pos → Bool) : ∀ L : List Pos,
    ((L.filter f).length : Int) = sumL L (fun p => if f p = true then 1 else 0)
  | [] => rfl
  | a :: l => by
    rw [sumL_cons, ← len_filter_eq f l]
    by_cases h : f a = true <;> simp [List.filter_cons, h] <;> omega

/-! ## R0 congruence -/

theorem rear_filter_congr (L : List Pos) (Va Vb : View) (d : Dir) (h : ∀ p ∈ L, Va.real p = Vb.real p) :
    L.filter (rearIn L Va d) = L.filter (rearIn L Vb d) := by
  apply List.filter_congr
  intro p hp
  unfold rearIn
  rw [h p hp]
  have : L.all (fun q => !(Va.real q && decide (sameRow d p q) && decide (dotD d q < dotD d p))) =
      L.all (fun q => !(Vb.real q && decide (sameRow d p q) && decide (dotD d q < dotD d p))) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    constructor
    · intro H q hq; have := H q hq; rwa [h q hq] at this
    · intro H q hq; have := H q hq; rwa [← h q hq] at this
  rw [this]

/-- (R0) -/
theorem rear_congr (L : List Pos) (Va Vb : View) (d : Dir) (h : ∀ p ∈ L, Va.real p = Vb.real p) :
    rearSum L Va d = rearSum L Vb d ∧ rearCnt L Va d = rearCnt L Vb d := by
  have hf := rear_filter_congr L Va Vb d h
  exact ⟨by unfold rearSum; rw [hf], by unfold rearCnt; rw [hf]⟩

/-! ## R3 loss / quiet -/

theorem real_eq_of_cnt {L : List Pos} {Va Vb : View} (hr : ∀ p, Vb.real p = true → Va.real p = true)
    (heq : cnt L Vb = cnt L Va) : ∀ p ∈ L, Va.real p = Vb.real p := by
  have hsub := filter_sub_of_imp L (Vb.real) (Va.real) (fun x _ hx => hr x hx)
  have hl : L.filter Vb.real = L.filter Va.real := hsub.eq_of_length heq
  intro p hp
  cases ha : Va.real p
  · cases hb : Vb.real p
    · rfl
    · rw [hr p hb] at ha; cases ha
  · have : p ∈ L.filter Va.real := List.mem_filter.2 ⟨hp, ha⟩
    rw [← hl] at this
    exact (List.mem_filter.1 this).2.symm

/-- (R3) real set only shrinks and the count is kept: the real sets agree on L (so R0 applies). -/
theorem loss_quiet {L : List Pos} {Va Vb : View} (hr : ∀ p, Vb.real p = true → Va.real p = true)
    (heq : cnt L Vb = cnt L Va) (d : Dir) :
    (∀ p ∈ L, Va.real p = Vb.real p) ∧ rearSum L Va d = rearSum L Vb d ∧ rearCnt L Va d = rearCnt L Vb d :=
  have h := real_eq_of_cnt hr heq
  ⟨h, rear_congr L Va Vb d h⟩

/-! ## swap core: Vb.real = Va.real - y + s -/

theorem swap_core {L : List Pos} (hL : L.Nodup) {Va Vb : View} (d : Dir)
    (ca : ∀ q, Va.real q = true → q ∈ L) (cb : ∀ q, Vb.real q = true → q ∈ L)
    {y s : Pos} (hys : sameRow d y s) (hy : Va.real y = true) (hs : Va.real s = false)
    (hVb : ∀ q, Vb.real q = true ↔ ((q ≠ y ∧ Va.real q = true) ∨ q = s)) :
    ∃ r r', rearP Va d r ∧ sameRow d y r ∧ rearCnt L Vb d = rearCnt L Va d ∧
      rearSum L Vb d = rearSum L Va d - dotD d r + dotD d r' ∧ dotD d r' ≤ dotD d s ∧
      (r ≠ y → dotD d r' ≤ dotD d r) := by
  have hsb : Vb.real s = true := (hVb s).2 (Or.inr rfl)
  have hyne : y ≠ s := by intro h; subst h; rw [hy] at hs; cases hs
  obtain ⟨r, hr, hyr⟩ := exists_rear d ca hy
  obtain ⟨r', hr', hsr'⟩ := exists_rear d cb hsb
  have hyr' : sameRow d y r' := sameRow_trans hys hsr'
  -- pointwise
  have pw : ∀ (f : Pos → Int) (p : Pos),
      (if rearIn L Vb d p = true then f p else 0) =
        ((if rearIn L Va d p = true then f p else 0) - (if p = r then f p else 0)) +
          (if p = r' then f p else 0) := by
    intro f p
    have kb := rearIn_iff d cb p
    have ka := rearIn_iff d ca p
    by_cases hp : sameRow d y p
    · have hb : rearIn L Vb d p = true ↔ p = r' := by
        rw [kb]; constructor
        · intro h; exact (rearP_unique hr' h (sameRow_trans (sameRow_symm hyr') hp)).symm
        · intro h; subst h; exact hr'
      have ha : rearIn L Va d p = true ↔ p = r := by
        rw [ka]; constructor
        · intro h; exact (rearP_unique hr h (sameRow_trans (sameRow_symm hyr) hp)).symm
        · intro h; subst h; exact hr
      have e1 : (if rearIn L Vb d p = true then f p else 0) = (if p = r' then f p else 0) := by simp [hb]
      have e2 : (if rearIn L Va d p = true then f p else 0) = (if p = r then f p else 0) := by simp [ha]
      rw [e1, e2]; omega
    · have hpr : p ≠ r := fun h => hp (h ▸ hyr)
      have hpr' : p ≠ r' := fun h => hp (h ▸ hyr')
      have hpy : p ≠ y := fun h => hp (h ▸ sameRow_refl d y)
      have hps : p ≠ s := fun h => hp (h ▸ hys)
      have e : rearIn L Vb d p = true ↔ rearIn L Va d p = true := by
        rw [kb, ka]; constructor
        · rintro ⟨h1, h2⟩
          refine ⟨((hVb p).1 h1).elim (fun h => h.2) (fun h => absurd h hps), fun q hq hsq => ?_⟩
          have hqy : q ≠ y := by
            intro h; subst h; exact hp (sameRow_symm hsq)
          exact h2 q ((hVb q).2 (Or.inl ⟨hqy, hq⟩)) hsq
        · rintro ⟨h1, h2⟩
          refine ⟨(hVb p).2 (Or.inl ⟨hpy, h1⟩), fun q hq hsq => ?_⟩
          rcases (hVb q).1 hq with ⟨_, hq'⟩ | hqs
          · exact h2 q hq' hsq
          · subst hqs; exact absurd (sameRow_trans hys (sameRow_symm hsq)) hp
      have e1 : (if p = r then f p else 0) = 0 := by simp [hpr]
      have e2 : (if p = r' then f p else 0) = 0 := by simp [hpr']
      rw [e1, e2]
      by_cases h : rearIn L Va d p = true
      · simp [h, e.2 h]
      · have : ¬ rearIn L Vb d p = true := fun hh => h (e.1 hh)
        simp [h, this]
  have hrL : r ∈ L := ca r hr.1
  have hr'L : r' ∈ L := cb r' hr'.1
  have tot : ∀ f : Pos → Int, sumL L (fun p => if rearIn L Vb d p = true then f p else 0) =
      sumL L (fun p => if rearIn L Va d p = true then f p else 0) - f r + f r' := by
    intro f
    rw [sumL_congr (fun p _ => pw f p), sumL_add, sumL_sub, sumL_single L hL r hrL f, sumL_single L hL r' hr'L f]
  have hsum := tot (dotD d)
  have hcnt := tot (fun _ => 1)
  have e3 : ∀ V, ((L.filter (rearIn L V d)).length : Int) =
      sumL L (fun p => if rearIn L V d p = true then 1 else 0) := fun V => len_filter_eq _ L
  refine ⟨r, r', hr, hyr, ?_, ?_, ?_, ?_⟩
  · unfold rearCnt
    have := e3 Vb; have := e3 Va
    omega
  · unfold rearSum
    rw [sum_filter_eq, sum_filter_eq]; exact hsum
  · exact Int.not_lt.1 (hr'.2 s hsb (sameRow_symm hsr'))
  · intro hne
    have hrb : Vb.real r = true := (hVb r).2 (Or.inl ⟨hne, hr.1⟩)
    have hrr' : sameRow d r' r := sameRow_trans (sameRow_symm hyr') hyr
    exact Int.not_lt.1 (hr'.2 r hrb hrr')

theorem swap_lt {L : List Pos} (hL : L.Nodup) {Va Vb : View} (d : Dir)
    (ca : ∀ q, Va.real q = true → q ∈ L) (cb : ∀ q, Vb.real q = true → q ∈ L)
    {y s : Pos} (hys : sameRow d y s) (hy : Va.real y = true) (hs : Va.real s = false)
    (hVb : ∀ q, Vb.real q = true ↔ ((q ≠ y ∧ Va.real q = true) ∨ q = s))
    (hlt : dotD d s < dotD d y) : rearCnt L Vb d = rearCnt L Va d ∧ rearSum L Vb d ≤ rearSum L Va d := by
  obtain ⟨r, r', hr, hyr, hc, hsum, h1, h2⟩ := swap_core hL d ca cb hys hy hs hVb
  refine ⟨hc, ?_⟩
  by_cases h : r = y
  · subst h; omega
  · have := h2 h; omega

theorem swap_one {L : List Pos} (hL : L.Nodup) {Va Vb : View} (d : Dir)
    (ca : ∀ q, Va.real q = true → q ∈ L) (cb : ∀ q, Vb.real q = true → q ∈ L)
    {y s : Pos} (hys : sameRow d y s) (hy : Va.real y = true) (hs : Va.real s = false)
    (hVb : ∀ q, Vb.real q = true ↔ ((q ≠ y ∧ Va.real q = true) ∨ q = s))
    (hle : dotD d s ≤ dotD d y + 1) : rearCnt L Vb d = rearCnt L Va d ∧ rearSum L Vb d ≤ rearSum L Va d + 1 := by
  obtain ⟨r, r', hr, hyr, hc, hsum, h1, h2⟩ := swap_core hL d ca cb hys hy hs hVb
  refine ⟨hc, ?_⟩
  by_cases h : r = y
  · subst h; omega
  · have := h2 h; omega

theorem swap_back {L : List Pos} (hL : L.Nodup) {Va Vb : View} (d : Dir)
    (ca : ∀ q, Va.real q = true → q ∈ L) (cb : ∀ q, Vb.real q = true → q ∈ L)
    {y s : Pos} (hys : sameRow d y s) (hy : Va.real y = true) (hs : Va.real s = false)
    (hVb : ∀ q, Vb.real q = true ↔ ((q ≠ y ∧ Va.real q = true) ∨ q = s))
    {z : Pos} (hz : Va.real z = true) (hzy : sameRow d y z) (hlt : dotD d z < dotD d y) :
    rearCnt L Vb d = rearCnt L Va d ∧ rearSum L Vb d ≤ rearSum L Va d := by
  obtain ⟨r, r', hr, hyr, hc, hsum, h1, h2⟩ := swap_core hL d ca cb hys hy hs hVb
  refine ⟨hc, ?_⟩
  have hrz : sameRow d r z := sameRow_trans (sameRow_symm hyr) hzy
  have := hr.2 z hz hrz
  have h : r ≠ y := by intro h; subst h; omega
  have := h2 h; omega

/-! ## R2 single move -/

theorem dotD_rel' {d e : Dir} (he : e.axis = d.axis) (p : Pos) (i : Int) :
    dotD d (p.rel e i) = dotD d p + i ∨ dotD d (p.rel e i) = dotD d p - i := by
  rcases axis_cases he with rfl | rfl
  · exact Or.inl (dotD_rel _ _ _)
  · exact Or.inr (dotD_rel_opp _ _ _)

/-- (R2) one block x moves to x.rel e (e along d, target not real in Va), everything else equal. -/
theorem single_move {L : List Pos} (hL : L.Nodup) {Va Vb : View} (d e : Dir) (he : e.axis = d.axis)
    (ca : ∀ q, Va.real q = true → q ∈ L) (cb : ∀ q, Vb.real q = true → q ∈ L)
    {x : Pos} (hx : Va.real x = true) (hs : Va.real (x.rel e) = false)
    (hVb : ∀ q, Vb.real q = true ↔ ((q ≠ x ∧ Va.real q = true) ∨ q = x.rel e)) :
    rearCnt L Vb d = rearCnt L Va d ∧ rearSum L Vb d ≤ rearSum L Va d + 1 := by
  refine swap_one hL d ca cb (sameRow_rel he x 1) hx hs hVb ?_
  rcases dotD_rel' he x 1 with h | h <;> omega

/-! ## R1 ray push -/

/-- (R1) the ray T = x+e, .., x+k e (k >= 1, all real in Va, e along d) is pushed one step by the pusher x
    (cell after the ray, x+(k+1)e, is not real in Va).  Vb.real q <-> (Va.real q and q not in T) or q = t+e, t in T. -/
theorem ray_push {L : List Pos} (hL : L.Nodup) {Va Vb : View} (d e : Dir) (he : e.axis = d.axis)
    (ca : ∀ q, Va.real q = true → q ∈ L) (cb : ∀ q, Vb.real q = true → q ∈ L)
    {x : Pos} (k : Nat) (hk : 1 ≤ k) (hx : Va.real x = true)
    (hT : ∀ i : Int, 1 ≤ i → i ≤ k → Va.real (x.rel e i) = true)
    (hend : Va.real (x.rel e ((k : Int) + 1)) = false)
    (hVb : ∀ q, Vb.real q = true ↔
      ((Va.real q = true ∧ ¬ ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ q = x.rel e i) ∨
        ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ q = x.rel e (i + 1))) :
    rearCnt L Vb d = rearCnt L Va d ∧ rearSum L Vb d ≤ rearSum L Va d := by
  have hy := hT 1 (by omega) (by omega)
  have hVb' : ∀ q, Vb.real q = true ↔
      ((q ≠ x.rel e 1 ∧ Va.real q = true) ∨ q = x.rel e ((k : Int) + 1)) := by
    intro q
    rw [hVb q]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, hi1, hi2, rfl⟩)
      · exact Or.inl ⟨fun h => h2 ⟨1, by omega, by omega, h⟩, h1⟩
      · by_cases hik : i = k
        · subst hik; exact Or.inr rfl
        · refine Or.inl ⟨fun h => pos_ne_of_ne x e (i + 1) 1 (by omega) h, hT _ (by omega) (by omega)⟩
    · rintro (⟨h1, h2⟩ | rfl)
      · by_cases hex : ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ q = x.rel e i
        · obtain ⟨i, hi1, hi2, rfl⟩ := hex
          have : i ≠ 1 := fun h => h1 (by rw [h])
          exact Or.inr ⟨i - 1, by omega, by omega, by congr 1; omega⟩
        · exact Or.inl ⟨h2, hex⟩
      · exact Or.inr ⟨k, by omega, by omega, rfl⟩
  have hys := sameRow_rel he x 1
  have hsy : sameRow d (x.rel e 1) (x.rel e ((k : Int) + 1)) :=
    sameRow_trans (sameRow_symm hys) (sameRow_rel he x _)
  rcases axis_cases he with rfl | rfl
  · refine swap_back hL e ca cb hsy hy hend hVb' (z := x) hx (sameRow_symm hys) ?_
    rw [dotD_rel]; omega
  · refine swap_lt hL d ca cb hsy hy hend hVb' ?_
    rw [dotD_rel_opp, dotD_rel_opp]; omega

/-! ## R4 shift -/

theorem sameRow_unshift (d : Dir) (k : Nat) (v : Vec)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (p q : Pos) :
    sameRow d (p.unshift v) (q.unshift v) ↔ sameRow d p q := by
  subst hv
  cases p; cases q
  cases d <;> simp [sameRow, dotD, Pos.rel, Dir.step, Pos.unshift] <;> omega

theorem dotD_unshift (d : Dir) (k : Nat) (v : Vec)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (p : Pos) :
    dotD d p = dotD d (p.unshift v) + k := by
  subst hv
  cases p
  cases d <;> simp [dotD, Dir.step, Pos.unshift] <;> omega

theorem rearP_shift {v : Vec} {V' V : View} (h : ShV v V' V) (d : Dir) (k : Nat)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (p : Pos) :
    rearP V' d p ↔ rearP V d (p.unshift v) := by
  unfold rearP
  rw [real_shift h p]
  refine and_congr Iff.rfl ⟨fun H q hq hs hlt => ?_, fun H q hq hs hlt => ?_⟩
  · have hq' : V'.real (q.shift v) = true := by rw [real_shift h, unshift_shift]; exact hq
    have hs' : sameRow d p (q.shift v) := by
      rw [← sameRow_unshift d k v hv, unshift_shift]; exact hs
    have e2 := dotD_unshift d k v hv (q.shift v)
    have e3 := dotD_unshift d k v hv p
    rw [unshift_shift] at e2
    exact H _ hq' hs' (by omega)
  · have hq' : V.real (q.unshift v) = true := by rw [← real_shift h]; exact hq
    have hs' : sameRow d (p.unshift v) (q.unshift v) := (sameRow_unshift d k v hv p q).2 hs
    have e2 := dotD_unshift d k v hv q
    have e3 := dotD_unshift d k v hv p
    exact H _ hq' hs' (by omega)

theorem sum_dot_shift (d : Dir) (k : Nat) (v : Vec)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) : ∀ l : List Pos,
    (l.map (dotD d)).sum = ((l.map (Pos.unshift v)).map (dotD d)).sum + (l.length : Int) * k
  | [] => by simp
  | x :: xs => by
    have := sum_dot_shift d k v hv xs
    have h2 := dotD_unshift d k v hv x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.add_mul] at this ⊢
    omega

/-- (R4) Vb is Va shifted by v = k * step d; L, L' any Nodup covers of the real cells of Va, Vb. -/
theorem rear_shift {v : Vec} {Vb Va : View} (h : ShV v Vb Va) (d : Dir) (k : Nat)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) {L L' : List Pos}
    (hn : L.Nodup) (hn' : L'.Nodup) (ca : ∀ q, Va.real q = true → q ∈ L)
    (cb : ∀ q, Vb.real q = true → q ∈ L') :
    rearCnt L' Vb d = rearCnt L Va d ∧ rearSum L' Vb d = rearSum L Va d + (rearCnt L Va d : Int) * k := by
  have hn1 : (L'.map (Pos.unshift v)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} hab hh => hab (unshift_inj v hh)) hn'
  have c1 : ∀ q, Va.real q = true → q ∈ L'.map (Pos.unshift v) := by
    intro q hq
    refine List.mem_map.2 ⟨q.shift v, cb _ ?_, unshift_shift v q⟩
    rw [real_shift h, unshift_shift]; exact hq
  have hperm : (L.filter (rearIn L Va d)).Perm ((L'.map (Pos.unshift v)).filter (rearIn (L'.map (Pos.unshift v)) Va d)) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist hn)
      (List.Nodup.sublist List.filter_sublist hn1)).2 (fun a => ?_)
    simp only [List.mem_filter, rearIn_iff d ca, rearIn_iff d c1]
    constructor
    · rintro ⟨_, hh⟩; exact ⟨c1 a hh.1, hh⟩
    · rintro ⟨_, hh⟩; exact ⟨ca a hh.1, hh⟩
  have hmap : (L'.filter (rearIn L' Vb d)).map (Pos.unshift v) =
      (L'.map (Pos.unshift v)).filter (rearIn (L'.map (Pos.unshift v)) Va d) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro p _
    simp only [Function.comp]
    rw [Bool.eq_iff_iff, rearIn_iff d cb, rearIn_iff d c1]
    exact rearP_shift h d k hv p
  have hlen : (L'.filter (rearIn L' Vb d)).length = (L.filter (rearIn L Va d)).length := by
    rw [← List.length_map (f := Pos.unshift v), hmap]; exact hperm.length_eq.symm
  refine ⟨hlen, ?_⟩
  unfold rearSum
  rw [sum_dot_shift d k v hv, hmap, perm_sum_int (hperm.map (dotD d)).symm]
  unfold rearCnt
  rw [hlen]

end UM.Speed.Rear

#print axioms UM.Speed.Rear.rear_congr
#print axioms UM.Speed.Rear.loss_quiet
#print axioms UM.Speed.Rear.single_move
#print axioms UM.Speed.Rear.ray_push
#print axioms UM.Speed.Rear.rear_shift
