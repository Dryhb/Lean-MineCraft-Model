/-
  UM.Speed.SlimeFreeA : per-tick and chain glue for the slime-free axis bound (see DefsR).
  RearOK d o a b : the rear sum rises by at most o (o = number of single-block moves), real cells never appear.
-/
import UM.Speed.DefsR
import UM.Speed.DensK3J

namespace UM.Speed
open UM

/-! ## rear sums only depend on the real set -/

theorem rear_congr (L : List Pos) (Va Vb : View) (d : Dir) (h : ∀ p ∈ L, Va.real p = Vb.real p) :
    rearSum L Va d = rearSum L Vb d := by
  have hf : L.filter (rearIn L Va d) = L.filter (rearIn L Vb d) := by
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
  unfold rearSum
  rw [hf]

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

def RearOK (d : Dir) (o : Nat) (a b : St) : Prop :=
  (∀ L, Cov L a b → cnt L b.view ≤ cnt L a.view) ∧
  (∀ L, Cov L a b → cnt L b.view = cnt L a.view → rearSum L b.view d ≤ rearSum L a.view d + (o : Int))

theorem RearOK.comp {d : Dir} {o1 o2 : Nat} {a m b : St} (h1 : RearOK d o1 a m) (h2 : RearOK d o2 m b)
    (f1 : Frame a m) (e2 : Ext m b) : RearOK d (o1 + o2) a b := by
  refine ⟨fun L c => Nat.le_trans (h2.1 L (cov_right f1 e2 c)) (h1.1 L (cov_left e2 c)), fun L c heq => ?_⟩
  have c1 := cov_left e2 c
  have c2 := cov_right f1 e2 c
  have m1 := h1.1 L c1
  have m2 := h2.1 L c2
  have e1 : cnt L m.view = cnt L a.view := by omega
  have e3 : cnt L b.view = cnt L m.view := by omega
  have r1 := h1.2 L c1 e1
  have r2 := h2.2 L c2 e3
  push_cast
  omega

theorem RearOK.of_real {d : Dir} {a b : St} (hr : ∀ p, b.view.real p = true → a.view.real p = true) :
    RearOK d 0 a b := by
  refine ⟨fun L _ => (filter_sub_of_imp L (b.view.real) (a.view.real) (fun x _ hx => hr x hx)).length_le,
    fun L _ heq => ?_⟩
  have := rear_congr L a.view b.view d (real_eq_of_cnt hr heq)
  omega

theorem cntK_all (L : List Pos) (V : View) : cntK allT L V = cnt L V := by
  unfold cntK cnt
  have : V.realK allT = V.real := funext fun p => by simp [View.realK, allT]
  rw [this]

theorem RearOK.of_p2 {d : Dir} {a b : St} {M : List (List BS)}
    (hA : AcctK allT (sumK allT M) M.length 0 a b)
    (hR : ∀ L, Cov L a b → cnt L b.view = cnt L a.view → rearSum L b.view d ≤ rearSum L a.view d + ones M) :
    RearOK d (ones M) a b := by
  refine ⟨fun L c => ?_, hR⟩
  have := (hA ⟨0, 0, 0⟩ L ⟨by decide, by decide, by decide⟩ c).1
  rwa [cntK_all, cntK_all] at this

theorem ones_append (M1 M2 : List (List BS)) : ones (M1 ++ M2) = ones M1 + ones M2 := by
  unfold ones; rw [List.filter_append, List.length_append]

theorem ones_le (M : List (List BS)) : ones M ≤ M.length := by
  unfold ones; exact List.length_filter_le _ _

theorem sumK_ones (M : List (List BS)) (h : MovesOK M) : sumK allT M + 11 * ones M ≤ 12 * M.length := by
  induction M with
  | nil => simp [sumK, ones]
  | cons m M ih =>
    have h1 : MovesOK M := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h m (List.mem_cons_self ..)
    have := ih h1
    have e : sumK allT (m :: M) = m.length + sumK allT M := by
      simp [sumK, allT]
    have e3 : ones (m :: M) = (if m.length == 1 then 1 else 0) + ones M := by
      unfold ones
      rw [List.filter_cons]
      by_cases hm : (m.length == 1) = true
      · simp [hm]; omega
      · simp [hm]
    rw [e, e3, List.length_cons]
    by_cases hm : (m.length == 1) = true
    · have : m.length = 1 := by simpa using hm
      simp [hm]; omega
    · have : m.length ≠ 1 := by simpa using hm
      simp [hm]
      have := h2.1
      have := h2.2
      have : m.length ≠ 0 := fun e => h2.1 (List.length_eq_zero_iff.1 e)
      omega

/-! ## slime-freeness through quiet steps -/

theorem slime_qs {a b : St} (h : Qs a b) (hs : SlimeFreeS a) : SlimeFreeS b := by
  intro p
  by_cases hm : (b.world p).isMoving = true
  · have e := Qs.moving h hm
    have hma : (a.world p).isMoving = true := by rw [e]; exact hm
    have : b.view.blk p = a.view.blk p := by
      rw [blk_m a p hma, blk_m b p hm, h.2.1 p]
    rw [this]; exact hs p
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    have hm2 : (a.world p).isMoving = false := by rw [CR_isMoving (h.2.2 p)]; exact hm'
    rw [blk_nm' _ _ hm']
    have ha := hs p
    rw [blk_nm' _ _ hm2] at ha
    change b.world p ≠ _ ∧ b.world p ≠ _
    rcases h.2.2 p with e | ⟨e, c⟩ | ⟨r, e⟩
    · rw [← e]; exact ha
    · constructor
      · intro hb; rw [hb] at e
        change (a.world p).btype = BType.slime at e
        rcases c with c | c | c | c <;> rw [c] at e <;> cases e
      · intro hb; rw [hb] at e
        change (a.world p).btype = BType.honey at e
        rcases c with c | c | c | c <;> rw [c] at e <;> cases e
    · rw [e]; simp
