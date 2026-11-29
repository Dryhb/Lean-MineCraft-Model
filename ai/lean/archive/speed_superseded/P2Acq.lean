/-
  UM.Speed.P2Acq : accounting library for phase 2.
  `Acq S G a b` : S pushed blocks, G units of weight gain (Acct S P 0 = Acq S (3(S+P))).
  Composition (needs Frame), sums over cover lists, the pointwise effect of cascades (CR).
-/
import UM.Speed.Quiet
import UM.Speed.Frame

namespace UM.Speed
open UM

def Acq (S G : Nat) (a b : St) : Prop :=
  ∀ (u : Vec) (L : List Pos), u.unit → Cov L a b →
    cnt L b.view ≤ cnt L a.view ∧
    (cnt L b.view = cnt L a.view →
      phi L u b.view ≤ phi L u a.view + S ∧ G + pot L a.view ≤ pot L b.view)

theorem Acq_iff (S P : Nat) (a b : St) : Acct S P 0 a b ↔ Acq S (3 * (S + P)) a b := by
  unfold Acct Acq
  simp only [Nat.zero_mul, Nat.add_zero]

/-! ### covers along a frame -/

theorem Touched.mono_right {a m b : St} (h1 : Ext a m) (h2 : Ext m b) {p : Pos} (h : Touched a m p) :
    Touched a b p := by
  obtain ⟨n1, e1, o, n, s, hw⟩ := h
  obtain ⟨n2, e2⟩ := h2
  exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc], o, n, s, List.mem_append.2 (Or.inr hw)⟩

theorem Touched.mono_left {a m b : St} (h1 : Ext a m) (h2 : Ext m b) {p : Pos} (h : Touched m b p) :
    Touched a b p := by
  obtain ⟨n2, e2, o, n, s, hw⟩ := h
  obtain ⟨n1, e1⟩ := h1
  exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc], o, n, s, List.mem_append.2 (Or.inl hw)⟩

theorem cov_split {L : List Pos} {a m b : St} (h : Cov L a b) (f1 : Frame a m) (f2 : Frame m b) :
    Cov L a m ∧ Cov L m b := by
  obtain ⟨hn, hna, ht⟩ := h
  refine ⟨⟨hn, hna, fun p hp => ht p (hp.mono_right f1.1 f2.1)⟩, hn, ?_, fun p hp => ht p (hp.mono_left f1.1 f2.1)⟩
  intro p hp
  by_cases he : m.world p = a.world p
  · exact hna p (by rw [← he]; exact hp)
  · exact ht p ((f1.2.1 p he).mono_right f1.1 f2.1)

theorem Acq.comp {S1 G1 S2 G2 : Nat} {a m b : St} (h1 : Acq S1 G1 a m) (h2 : Acq S2 G2 m b)
    (f1 : Frame a m) (f2 : Frame m b) : Acq (S1 + S2) (G1 + G2) a b := by
  intro u L hu hc
  obtain ⟨c1, c2⟩ := cov_split hc f1 f2
  obtain ⟨x1, y1⟩ := h1 u L hu c1
  obtain ⟨x2, y2⟩ := h2 u L hu c2
  refine ⟨Nat.le_trans x2 x1, fun he => ?_⟩
  have e1 : cnt L m.view = cnt L a.view := Nat.le_antisymm x1 (he ▸ x2)
  obtain ⟨p1, q1⟩ := y1 e1
  obtain ⟨p2, q2⟩ := y2 (he.trans e1.symm)
  constructor <;> omega

theorem Acq.mono {S G G' : Nat} {a b : St} (h : Acq S G a b) (hg : G' ≤ G) : Acq S G' a b :=
  fun u L hu hc => by
    obtain ⟨x, y⟩ := h u L hu hc
    exact ⟨x, fun he => by obtain ⟨p, q⟩ := y he; exact ⟨p, by omega⟩⟩

theorem Acq.relaxS {S S' G : Nat} {a b : St} (h : Acq S G a b) (hs : S ≤ S') : Acq S' G a b :=
  fun u L hu hc => by
    obtain ⟨x, y⟩ := h u L hu hc
    exact ⟨x, fun he => by obtain ⟨p, q⟩ := y he; exact ⟨by omega, q⟩⟩

theorem Acq.refl (a : St) : Acq 0 0 a a := fun u L _ _ => ⟨Nat.le_refl _, fun _ => ⟨by omega, by omega⟩⟩

/-! ### sums over cover lists -/

def sumL (L : List Pos) (f : Pos → Int) : Int := (L.map f).sum

theorem sumL_cons (p : Pos) (L : List Pos) (f : Pos → Int) : sumL (p :: L) f = f p + sumL L f := by
  simp [sumL]

theorem sumL_nil (f : Pos → Int) : sumL [] f = 0 := rfl

theorem sumL_congr {L : List Pos} {f g : Pos → Int} (h : ∀ p ∈ L, f p = g p) : sumL L f = sumL L g := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [sumL_cons, sumL_cons, h p (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem sumL_le {L : List Pos} {f g : Pos → Int} (h : ∀ p ∈ L, f p ≤ g p) : sumL L f ≤ sumL L g := by
  induction L with
  | nil => exact Int.le_refl _
  | cons p L ih =>
    rw [sumL_cons, sumL_cons]
    have := h p (List.mem_cons_self ..)
    have := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    omega

theorem sumL_add (L : List Pos) (f g : Pos → Int) : sumL L (fun p => f p + g p) = sumL L f + sumL L g := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [sumL_cons, sumL_cons, sumL_cons, ih]; omega

theorem sumL_sub (L : List Pos) (f g : Pos → Int) : sumL L (fun p => f p - g p) = sumL L f - sumL L g := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [sumL_cons, sumL_cons, sumL_cons, ih]; omega

theorem sumL_eq_of_le {L : List Pos} {f g : Pos → Int} (h : ∀ p ∈ L, f p ≤ g p) (he : sumL L g ≤ sumL L f) :
    ∀ p ∈ L, f p = g p := by
  induction L with
  | nil => intro p hp; cases hp
  | cons q L ih =>
    rw [sumL_cons, sumL_cons] at he
    have h1 := h q (List.mem_cons_self ..)
    have h2 := sumL_le (L := L) (f := f) (g := g) (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have e1 : f q = g q := by omega
    have e2 : sumL L g ≤ sumL L f := by omega
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact e1
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) e2 p hp

theorem cnt_eq (L : List Pos) (V : View) :
    (cnt L V : Int) = sumL L (fun p => if V.real p then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [sumL_cons, ← ih]; unfold cnt
    by_cases h : V.real p = true <;> simp [List.filter_cons, h] <;> omega

theorem phi_eq (L : List Pos) (u : Vec) (V : View) :
    phi L u V = sumL L (fun p => if V.real p then dot u p else 0) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [sumL_cons, ← ih]; unfold phi
    by_cases h : V.real p = true <;> simp [List.filter_cons, h]

theorem pot_eq (L : List Pos) (V : View) :
    (pot L V : Int) = sumL L (fun p => if V.real p then (V.w p : Int) else 0) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [sumL_cons, ← ih]; unfold pot
    by_cases h : V.real p = true <;> simp [List.filter_cons, h] <;> omega

/-! ### pointwise effect of cascades -/

theorem w_zero_of (V : View) (p : Pos) (h1 : ∀ s f, V.world p ≠ .moving s f)
    (h2 : ∀ s f, V.world p ≠ .piston s f true) : V.w p = 0 := by
  unfold View.w
  cases hx : V.world p with
  | moving s f => exact absurd hx (h1 s f)
  | piston s f e =>
    cases e
    · rfl
    · exact absurd hx (h2 s f)
  | _ => rfl

theorem real_of_nonmoving (V : View) (p : Pos) (h : ∀ s f, V.world p ≠ .moving s f) :
    V.real p = realBS (V.world p) := by
  unfold View.real
  cases hx : V.world p with
  | moving s f => exact absurd hx (h s f)
  | _ => rfl

theorem cls_not_moving {x : BS} (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock) :
    (∀ s f, x ≠ .moving s f) ∧ (∀ s f e, x ≠ .piston s f e) ∧ realBS x = true := by
  rcases class_cases x c with ⟨f, pw, rfl⟩ | ⟨l, rfl⟩ | ⟨i, k, pw, rfl⟩ <;>
    refine ⟨?_, ?_, rfl⟩ <;> intros <;> intro h <;> cases h

theorem cr_cell {Va Vb : View} (hw : ∀ p, CR (Va.world p) (Vb.world p)) (hb : ∀ p, Va.be p = Vb.be p)
    (p : Pos) :
    (Vb.real p = true → Va.real p = true) ∧ (Vb.real p = true → Va.w p ≤ Vb.w p) := by
  have hc := hw p
  by_cases hm : ∃ s f, Vb.world p = .moving s f
  · obtain ⟨s, f, hy⟩ := hm
    have hx : Va.world p = .moving s f := by
      have := CR_moving hc (by rw [hy]; rfl); rw [hy] at this; exact this
    have e1 : Va.real p = Vb.real p := by simp [View.real, hx, hy, hb p]
    have e2 : Va.w p = Vb.w p := by simp [View.w, hx, hy, hb p]
    exact ⟨fun h => e1 ▸ h, fun _ => e2 ▸ Nat.le_refl _⟩
  · have hnm : ∀ s f, Vb.world p ≠ .moving s f := fun s f h => hm ⟨s, f, h⟩
    have hrb : Vb.real p = realBS (Vb.world p) := real_of_nonmoving _ _ hnm
    -- the shape of Va.world p
    have hxy : Va.world p = Vb.world p ∨
        ((Va.world p).btype = (Vb.world p).btype ∧
          ((Va.world p).btype = .observer ∨ (Va.world p).btype = .lamp ∨ (Va.world p).btype = .noteBlock)) ∨
        (RA (Va.world p) ∧ Vb.world p = .air) := hc
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rw [hrb] at hr
      rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
      · rw [real_of_nonmoving _ _ (by rw [h]; exact hnm), h]; exact hr
      · obtain ⟨n1, n2, n3⟩ := cls_not_moving c
        rw [real_of_nonmoving _ _ n1]; exact n3
      · rw [h] at hr; simp [realBS] at hr
    · rw [hrb] at hr
      by_cases he : ∃ s f, Vb.world p = .piston s f true
      · obtain ⟨s, f, hy⟩ := he
        have hx : Va.world p = Vb.world p := by
          rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
          · exact h
          · exfalso; rw [hy] at e; rcases c with c | c | c <;> rw [c] at e <;> cases s <;> simp [BS.btype] at e
          · rw [hy] at h; cases h
        -- both are extended pistons; compare the cell two ahead
        have hz := hw (p.rel f 2)
        have hbz := hb (p.rel f 2)
        rw [hy] at hx
        by_cases hzm : ∃ s' f', Vb.world (p.rel f 2) = .moving s' f'
        · obtain ⟨s', f', hzy⟩ := hzm
          have hzx : Va.world (p.rel f 2) = Vb.world (p.rel f 2) := CR_moving hz (by rw [hzy]; rfl)
          have : Va.w p = Vb.w p := by
            simp only [View.w, hx, hy]
            rw [hzx, hbz]
          exact this ▸ Nat.le_refl _
        · have hzn : ∀ s' f', Va.world (p.rel f 2) ≠ .moving s' f' := by
            intro s' f' h
            have := CR_hasBE hz (by rw [h]; rfl)
            rw [h] at this
            exact hzm ⟨s', f', this⟩
          have h0 : Va.w p = 0 := by
            simp only [View.w, hx]
            cases hh : Va.world (p.rel f 2) with
            | moving s' f' => exact absurd hh (hzn s' f')
            | _ => simp
          omega
      · have h0 : Va.w p = 0 := by
          apply w_zero_of
          · intro s f h
            rcases hxy with h' | ⟨e, c⟩ | ⟨r, h'⟩
            · rw [h] at h'; exact hnm s f h'.symm
            · rw [h] at e c; simp [BS.btype] at e c
            · rw [h] at r; rcases r with r | ⟨a, b, c, r⟩ | ⟨a, b, r⟩ <;> cases r
          · intro s f h
            rcases hxy with h' | ⟨e', c⟩ | ⟨r, h'⟩
            · rw [h] at h'; exact he ⟨s, f, h'.symm⟩
            · rw [h] at c; cases s <;> simp [BS.btype] at c
            · rw [h'] at hr; simp [realBS] at hr
        omega

theorem cnt_le_of_cr {Va Vb : View} (hw : ∀ p, CR (Va.world p) (Vb.world p)) (hb : ∀ p, Va.be p = Vb.be p)
    (L : List Pos) : cnt L Vb ≤ cnt L Va ∧
    (cnt L Vb = cnt L Va → (∀ p ∈ L, Vb.real p = Va.real p) ∧ pot L Va ≤ pot L Vb) := by
  have hle : ∀ p ∈ L, (if Vb.real p then (1 : Int) else 0) ≤ (if Va.real p then 1 else 0) := by
    intro p _
    have := (cr_cell hw hb p).1
    by_cases h : Vb.real p = true
    · simp [h, this h]
    · simp [h]; split <;> omega
  have h1 := sumL_le hle
  rw [← cnt_eq, ← cnt_eq] at h1
  refine ⟨by omega, fun he => ?_⟩
  have h2 := sumL_eq_of_le hle (by rw [← cnt_eq, ← cnt_eq]; omega)
  have hr : ∀ p ∈ L, Vb.real p = Va.real p := by
    intro p hp
    have := h2 p hp
    by_cases h : Vb.real p = true <;> by_cases h' : Va.real p = true <;> simp_all
  refine ⟨hr, ?_⟩
  have : (pot L Va : Int) ≤ pot L Vb := by
    rw [pot_eq, pot_eq]
    apply sumL_le
    intro p hp
    by_cases h : Vb.real p = true
    · have hh := (cr_cell hw hb p).2 h
      have := hr p hp
      simp [h, ← this] at *
      exact_mod_cast hh
    · have := hr p hp
      simp [this] at h
      simp [h, this]
  omega

theorem Qs.acq0 {a b : St} (h : Qs a b) : Acq 0 0 a b := by
  intro u L _ _
  have hw : ∀ p, CR (a.view.world p) (b.view.world p) := h.2.2
  have hb : ∀ p, a.view.be p = b.view.be p := fun p => by simp [St.view, h.2.1 p]
  obtain ⟨c1, c2⟩ := cnt_le_of_cr hw hb L
  refine ⟨c1, fun he => ?_⟩
  obtain ⟨hr, hp⟩ := c2 he
  refine ⟨?_, by omega⟩
  have : phi L u b.view = phi L u a.view := by
    rw [phi_eq, phi_eq]
    apply sumL_congr
    intro p hp; rw [hr p hp]
  omega

end UM.Speed
