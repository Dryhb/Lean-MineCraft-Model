/-
  UM.Speed.P2KAcq : class-restricted accounting library (K-versions of P2Acq): `AcqK`, composition,
  cntK/phiK/potK as sums, pointwise effect of cascades (CR) on class-k real cells.
-/
import UM.Speed.DefsK
import UM.Speed.P2RetAV

namespace UM.Speed
open UM

def AcqK (k : BType → Bool) (S G : Nat) (a b : St) : Prop :=
  ∀ (u : Vec) (L : List Pos), u.unit → Cov L a b →
    cntK k L b.view ≤ cntK k L a.view ∧
    (cntK k L b.view = cntK k L a.view →
      phiK k L u b.view ≤ phiK k L u a.view + S ∧ G + potK k L a.view ≤ potK k L b.view)

theorem AcqK_iff (k : BType → Bool) (S P : Nat) (a b : St) : AcctK k S P 0 a b ↔ AcqK k S (3 * (S + P)) a b := by
  unfold AcctK AcqK
  simp only [Nat.zero_mul, Nat.add_zero]

theorem AcqK.comp {k : BType → Bool} {S1 G1 S2 G2 : Nat} {a m b : St} (h1 : AcqK k S1 G1 a m)
    (h2 : AcqK k S2 G2 m b) (f1 : Frame a m) (f2 : Frame m b) : AcqK k (S1 + S2) (G1 + G2) a b := by
  intro u L hu hc
  obtain ⟨c1, c2⟩ := cov_split hc f1 f2
  obtain ⟨x1, y1⟩ := h1 u L hu c1
  obtain ⟨x2, y2⟩ := h2 u L hu c2
  refine ⟨Nat.le_trans x2 x1, fun he => ?_⟩
  have e1 : cntK k L m.view = cntK k L a.view := Nat.le_antisymm x1 (he ▸ x2)
  obtain ⟨p1, q1⟩ := y1 e1
  obtain ⟨p2, q2⟩ := y2 (he.trans e1.symm)
  constructor <;> omega

theorem AcqK.mono {k : BType → Bool} {S G G' : Nat} {a b : St} (h : AcqK k S G a b) (hg : G' ≤ G) :
    AcqK k S G' a b :=
  fun u L hu hc => by
    obtain ⟨x, y⟩ := h u L hu hc
    exact ⟨x, fun he => by obtain ⟨p, q⟩ := y he; exact ⟨p, by omega⟩⟩

theorem AcqK.relaxS {k : BType → Bool} {S S' G : Nat} {a b : St} (h : AcqK k S G a b) (hs : S ≤ S') :
    AcqK k S' G a b :=
  fun u L hu hc => by
    obtain ⟨x, y⟩ := h u L hu hc
    exact ⟨x, fun he => by obtain ⟨p, q⟩ := y he; exact ⟨by omega, q⟩⟩

theorem AcqK.refl (k : BType → Bool) (a : St) : AcqK k 0 0 a a :=
  fun u L _ _ => ⟨Nat.le_refl _, fun _ => ⟨by omega, by omega⟩⟩

/-! ### sums -/

theorem cntK_eq (k : BType → Bool) (L : List Pos) (V : View) :
    (cntK k L V : Int) = sumL L (fun p => if V.realK k p then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [sumL_cons, ← ih]; unfold cntK
    by_cases h : V.realK k p = true <;> simp [List.filter_cons, h] <;> omega

theorem phiK_eq (k : BType → Bool) (L : List Pos) (u : Vec) (V : View) :
    phiK k L u V = sumL L (fun p => if V.realK k p then dot u p else 0) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [sumL_cons, ← ih]; unfold phiK
    by_cases h : V.realK k p = true <;> simp [List.filter_cons, h]

theorem potK_eq (k : BType → Bool) (L : List Pos) (V : View) :
    (potK k L V : Int) = sumL L (fun p => if V.realK k p then (V.w p : Int) else 0) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [sumL_cons, ← ih]; unfold potK
    by_cases h : V.realK k p = true <;> simp [List.filter_cons, h] <;> omega

/-! ### cascades keep the block class -/

theorem realK_real {k : BType → Bool} {V : View} {q : Pos} (h : V.realK k q = true) : V.real q = true := by
  unfold View.realK at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem realK_cls {k : BType → Bool} {V : View} {q : Pos} (h : V.realK k q = true) :
    k (V.blk q).btype = true := by
  unfold View.realK at h; simp only [Bool.and_eq_true] at h; exact h.2

theorem realK_of {k : BType → Bool} {V : View} {q : Pos} (h1 : V.real q = true)
    (h2 : k (V.blk q).btype = true) : V.realK k q = true := by
  unfold View.realK; simp [h1, h2]

theorem blk_nm (V : View) (q : Pos) (h : ∀ s f, V.world q ≠ .moving s f) : V.blk q = V.world q := by
  unfold View.blk
  cases hx : V.world q with
  | moving s f => exact absurd hx (h s f)
  | _ => rfl

theorem cr_blk {Va Vb : View} {q : Pos} (hc : CR (Va.world q) (Vb.world q)) (hbq : Va.be q = Vb.be q)
    (hr : Vb.real q = true) : (Va.blk q).btype = (Vb.blk q).btype := by
  by_cases hm : ∃ s f, Vb.world q = .moving s f
  · obtain ⟨s, f, hy⟩ := hm
    have hx : Va.world q = .moving s f := by
      have := CR_moving hc (by rw [hy]; rfl); rw [hy] at this; exact this
    simp [View.blk, hx, hy, hbq]
  · have hnm : ∀ s f, Vb.world q ≠ .moving s f := fun s f h => hm ⟨s, f, h⟩
    have hxy : Va.world q = Vb.world q ∨
        ((Va.world q).btype = (Vb.world q).btype ∧
          ((Va.world q).btype = .observer ∨ (Va.world q).btype = .lamp ∨ (Va.world q).btype = .noteBlock)) ∨
        (RA (Va.world q) ∧ Vb.world q = .air) := hc
    rw [blk_nm Vb q hnm]
    rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
    · rw [blk_nm Va q (by rw [h]; exact hnm), h]
    · obtain ⟨n1, -, -⟩ := cls_not_moving c
      rw [blk_nm Va q n1]; exact e
    · rw [Ret.real_air h] at hr; cases hr

theorem realK_of_cr {k : BType → Bool} {Va Vb : View} {q : Pos} (hc : CR (Va.world q) (Vb.world q))
    (hbq : Va.be q = Vb.be q) (h : Vb.realK k q = true) : Va.realK k q = true := by
  have hr := realK_real h
  refine realK_of (Ret.cr_real hc hbq hr) ?_
  rw [cr_blk hc hbq hr]; exact realK_cls h

theorem cr_cell2K (k : BType → Bool) {Va Vb : View} (q : Pos) (hc : CR (Va.world q) (Vb.world q))
    (hbq : Va.be q = Vb.be q)
    (hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NC Va z) :
    (Vb.realK k q = true → Va.realK k q = true) ∧ (Vb.realK k q = true → Va.w q ≤ Vb.w q) :=
  ⟨fun h => realK_of_cr hc hbq h, fun h => (cr_cell2 q hc hbq hz).2 (realK_real h)⟩

theorem cntK_le_of_cr (k : BType → Bool) {Va Vb : View} (hw : ∀ p, CR (Va.world p) (Vb.world p))
    (hb : ∀ p, Va.be p = Vb.be p) (L : List Pos) : cntK k L Vb ≤ cntK k L Va ∧
    (cntK k L Vb = cntK k L Va → (∀ p ∈ L, Vb.realK k p = Va.realK k p) ∧ potK k L Va ≤ potK k L Vb) := by
  have hle : ∀ p ∈ L, (if Vb.realK k p then (1 : Int) else 0) ≤ (if Va.realK k p then 1 else 0) := by
    intro p _
    have := fun h => realK_of_cr (k := k) (hw p) (hb p) h
    by_cases h : Vb.realK k p = true
    · simp [h, this h]
    · simp [h]; split <;> omega
  have h1 := sumL_le hle
  rw [← cntK_eq, ← cntK_eq] at h1
  refine ⟨by omega, fun he => ?_⟩
  have h2 := sumL_eq_of_le hle (by rw [← cntK_eq, ← cntK_eq]; omega)
  have hr : ∀ p ∈ L, Vb.realK k p = Va.realK k p := by
    intro p hp
    have := h2 p hp
    by_cases h : Vb.realK k p = true <;> by_cases h' : Va.realK k p = true <;> simp_all
  refine ⟨hr, ?_⟩
  have : (potK k L Va : Int) ≤ potK k L Vb := by
    rw [potK_eq, potK_eq]
    apply sumL_le
    intro p hp
    by_cases h : Vb.realK k p = true
    · have hh := (cr_cell (Va := Va) (Vb := Vb) hw hb p).2 (realK_real h)
      have := hr p hp
      simp [h, ← this] at *
      exact_mod_cast hh
    · have := hr p hp
      simp [this] at h
      simp [h, this]
  omega

theorem Qs.acqK0 (k : BType → Bool) {a b : St} (h : Qs a b) : AcqK k 0 0 a b := by
  intro u L _ _
  have hw : ∀ p, CR (a.view.world p) (b.view.world p) := h.2.2
  have hb : ∀ p, a.view.be p = b.view.be p := fun p => by simp [St.view, h.2.1 p]
  obtain ⟨c1, c2⟩ := cntK_le_of_cr k hw hb L
  refine ⟨c1, fun he => ?_⟩
  obtain ⟨hr, hp⟩ := c2 he
  refine ⟨?_, by omega⟩
  have : phiK k L u b.view = phiK k L u a.view := by
    rw [phiK_eq, phiK_eq]
    apply sumL_congr
    intro p hp; rw [hr p hp]
  omega

end UM.Speed
#print axioms UM.Speed.Qs.acqK0
