import UM.Speed.DefsK
import UM.Speed.P2Acq
import UM.Speed.P2Shadow
import UM.Speed.P2Ev
import UM.Speed.P2ExtAsm

/-! ## (from P2KAcq) -/
/-
  UM.Speed.P2KAcq : class-restricted accounting library (K-versions of P2Acq): `AcqK`, composition,
  cntK/phiK/potK as sums, pointwise effect of cascades (CR) on class-k real cells.
-/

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
          ((Va.world q).btype = .observer ∨ (Va.world q).btype = .lamp ∨ (Va.world q).btype = .noteBlock ∨ (Va.world q).btype = .trapdoor)) ∨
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

/-! ## (from P2KCore) -/
/-
  NOTE: AVK_rel is deliberately absent: P2K is false under Inv'' (see report: vanishing real non-class cell
  removes a class-k piston's weight when a live BE has progressO = 2).
  UM.Speed.P2KCore : K-versions of the AV lemmas (view-level accounting for the real blocks of class k).
-/

namespace UM.Speed
open UM

def AVK (k : BType → Bool) (S G : Nat) (Va Vb : View) : Prop :=
  ∀ (u : Vec) (L : List Pos), u.unit → L.Nodup → (∀ p, Va.world p ≠ .air → p ∈ L) →
    (∀ p, Vb.world p ≠ .air → p ∈ L) →
    cntK k L Vb ≤ cntK k L Va ∧
    (cntK k L Vb = cntK k L Va → phiK k L u Vb ≤ phiK k L u Va + S ∧ G + potK k L Va ≤ potK k L Vb)

theorem AcqK_of_AVK {k : BType → Bool} {S G : Nat} {a b : St} (hF : Frame a b) (h : AVK k S G a.view b.view) :
    AcqK k S G a b := by
  intro u L hu hc
  obtain ⟨hn, hna, ht⟩ := hc
  refine h u L hu hn hna ?_
  intro p hp
  by_cases he : b.world p = a.world p
  · exact hna p (by rw [← he]; exact hp)
  · exact ht p (hF.2.1 p he)

theorem avCompK (k : BType → Bool) : ∀ S1 G1 S2 G2 (Va Vm Vb : View), AVK k S1 G1 Va Vm → AVK k S2 G2 Vm Vb →
    (∀ p, Vm.world p ≠ .air → Va.world p ≠ .air ∨ Vb.world p ≠ .air) → AVK k (S1 + S2) (G1 + G2) Va Vb := by
  intro S1 G1 S2 G2 Va Vm Vb h1 h2 hm u L hu hn hLa hLb
  have hLm : ∀ p, Vm.world p ≠ .air → p ∈ L := by
    intro p hp
    rcases hm p hp with h | h
    · exact hLa p h
    · exact hLb p h
  obtain ⟨x1, y1⟩ := h1 u L hu hn hLa hLm
  obtain ⟨x2, y2⟩ := h2 u L hu hn hLm hLb
  refine ⟨Nat.le_trans x2 x1, fun he => ?_⟩
  have e1 : cntK k L Vm = cntK k L Va := Nat.le_antisymm x1 (he ▸ x2)
  obtain ⟨p1, q1⟩ := y1 e1
  obtain ⟨p2, q2⟩ := y2 (he.trans e1.symm)
  constructor <;> omega

/-- pointwise accounting: no real cell appears, weights of surviving real cells do not drop,
    and the cell `p` gains `G`. -/
theorem AVK_pt (k : BType → Bool) (Va Vb : View) (p : Pos) (G : Nat)
    (h1 : ∀ q, Vb.realK k q = true → Va.realK k q = true)
    (h2 : ∀ q, Vb.realK k q = true → Va.w q + (if q = p then G else 0) ≤ Vb.w q)
    (h3 : 0 < G → Vb.realK k p = true) : AVK k 0 G Va Vb := by
  intro u L hu hLn hLa hLb
  let ra : Pos → Int := fun q => if Va.realK k q then 1 else 0
  let rb : Pos → Int := fun q => if Vb.realK k q then 1 else 0
  have hle : ∀ q ∈ L, rb q ≤ ra q := by
    intro q _
    by_cases h : Vb.realK k q = true
    · simp [rb, ra, h, h1 q h]
    · have : rb q = 0 := by simp [rb, h]
      by_cases h' : Va.realK k q = true <;> simp [this, ra, h']
  have hcnt_a : (cntK k L Va : Int) = sumL L ra := cntK_eq k L Va
  have hcnt_b : (cntK k L Vb : Int) = sumL L rb := cntK_eq k L Vb
  have hs := sumL_le hle
  refine ⟨by omega, fun he => ?_⟩
  have heq : ∀ q ∈ L, rb q = ra q := sumL_eq_of_le hle (by omega)
  have hpb : ∀ q, (if Vb.realK k q then dot u q else 0) = rb q * dot u q := by
    intro q; by_cases h : Vb.realK k q = true <;> simp [rb, h]
  have hpa : ∀ q, (if Va.realK k q then dot u q else 0) = ra q * dot u q := by
    intro q; by_cases h : Va.realK k q = true <;> simp [ra, h]
  have hphi : phiK k L u Vb = phiK k L u Va := by
    rw [phiK_eq k, phiK_eq k, sumL_congr (fun q _ => hpb q), sumL_congr (fun q _ => hpa q)]
    exact sumL_congr (fun q hq => by rw [heq q hq])
  refine ⟨by omega, ?_⟩
  let wa : Pos → Int := fun q => (Va.w q : Int)
  let wb : Pos → Int := fun q => (Vb.w q : Int)
  have hpt : ∀ q ∈ L, ra q * wa q + (if q = p then (G : Int) else 0) ≤ rb q * wb q := by
    intro q hq
    by_cases h : Vb.realK k q = true
    · have e1 : rb q = 1 := by simp [rb, h]
      have e2 : ra q = 1 := by simp [ra, h1 q h]
      have := h2 q h
      by_cases hq' : q = p
      · subst hq'; simp [e1, e2, wa, wb] at this ⊢; omega
      · simp [e1, e2, wa, wb, hq'] at this ⊢; omega
    · have e1 : rb q = 0 := by simp [rb, h]
      have e2 : ra q = 0 := by have := heq q hq; omega
      by_cases hq' : q = p
      · subst hq'
        by_cases hG : 0 < G
        · exact absurd (h3 hG) h
        · have : G = 0 := by omega
          simp [e1, e2, this]
      · simp [e1, e2, hq']
  have hpL : 0 < G → p ∈ L := by
    intro hG
    exact hLb p (real_ne_air _ _ (realK_real (h3 hG)))
  have hsum := sumL_le hpt
  have hG : sumL L (fun q => if q = p then (G : Int) else 0) = if 0 < G then (G : Int) else 0 := by
    by_cases hG : 0 < G
    · rw [sumL_single L hLn p (hpL hG) (fun _ => (G : Int))]; simp [hG]
    · have : G = 0 := by omega
      subst this; simp [sumL_zero]
  rw [sumL_add, hG] at hsum
  have hpot_a : (potK k L Va : Int) = sumL L (fun q => ra q * wa q) := by
    rw [potK_eq k]; apply sumL_congr; intro q _; by_cases h : Va.realK k q = true <;> simp [ra, wa, h]
  have hpot_b : (potK k L Vb : Int) = sumL L (fun q => rb q * wb q) := by
    rw [potK_eq k]; apply sumL_congr; intro q _; by_cases h : Vb.realK k q = true <;> simp [rb, wb, h]
  by_cases hG0 : 0 < G
  · simp [hG0] at hsum; omega
  · have : G = 0 := by omega
    subst this; simp at hsum; omega

/-- a real cell disappears and no real cell appears: the count drops. -/
theorem AVK_loss (k : BType → Bool) (Va Vb : View) (p : Pos) (S G : Nat)
    (h1 : ∀ q, Vb.realK k q = true → Va.realK k q = true)
    (hp : Va.realK k p = true) (hp' : Vb.realK k p = false) : AVK k S G Va Vb := by
  intro u L hu hLn hLa hLb
  let ra : Pos → Int := fun q => if Va.realK k q then 1 else 0
  let rb : Pos → Int := fun q => if Vb.realK k q then 1 else 0
  have hle : ∀ q ∈ L, rb q ≤ ra q := by
    intro q _
    by_cases h : Vb.realK k q = true
    · simp [rb, ra, h, h1 q h]
    · have : rb q = 0 := by simp [rb, h]
      by_cases h' : Va.realK k q = true <;> simp [this, ra, h']
  have hcnt_a : (cntK k L Va : Int) = sumL L ra := cntK_eq k L Va
  have hcnt_b : (cntK k L Vb : Int) = sumL L rb := cntK_eq k L Vb
  have hs := sumL_le hle
  have hpL : p ∈ L := hLa p (real_ne_air _ _ (realK_real hp))
  have hlt : ∃ q ∈ L, rb q < ra q := ⟨p, hpL, by simp [rb, ra, hp, hp']⟩
  have : sumL L rb < sumL L ra := by
    by_cases h : sumL L rb < sumL L ra
    · exact h
    · exfalso
      have := sumL_eq_of_le hle (by omega) p hpL
      simp [rb, ra, hp, hp'] at this
  refine ⟨by omega, fun he => by omega⟩


/-- one cell `p` is edited, everything else is quiet; `p` was not weight-bearing before. -/
theorem AVK_edit (k : BType → Bool) (Va Vb : View) (p : Pos) (G : Nat)
    (hcr : ∀ q, q ≠ p → CR (Va.world q) (Vb.world q) ∧ Va.be q = Vb.be q)
    (hp0 : NC Va p)
    (hp : Vb.realK k p = true → Va.realK k p = true ∧ Va.w p + G ≤ Vb.w p)
    (hG : 0 < G → Vb.realK k p = true) : AVK k 0 G Va Vb := by
  have hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NC Va z := by
    intro z
    by_cases h : z = p
    · subst h; exact Or.inr hp0
    · exact Or.inl (hcr z h)
  apply AVK_pt k Va Vb p G
  · intro q hq
    by_cases h : q = p
    · subst h; exact (hp hq).1
    · exact (cr_cell2K k q (hcr q h).1 (hcr q h).2 hz).1 hq
  · intro q hq
    by_cases h : q = p
    · subst h; simp; exact (hp hq).2
    · simp only [h, ite_false, Nat.add_zero]
      exact (cr_cell2K k q (hcr q h).1 (hcr q h).2 hz).2 hq
  · exact hG


theorem acq_moveK (k : BType → Bool) (Va Vb : View) (T : List Pos) (d : Dir) (hTn : T.Nodup)
    (hT : ∀ x ∈ T, Va.realK k x = true ∧ Va.w x = 0)
    (hCl : ∀ x ∈ T, Va.realK k (x.rel d) = false ∨ x.rel d ∈ T)
    (hY : ∀ x ∈ T, Vb.realK k (x.rel d) = true ∧ Vb.w (x.rel d) = 3)
    (hV : ∀ x ∈ T, (∀ x' ∈ T, x'.rel d ≠ x) → Vb.realK k x = false)
    (pp : Pos) (G' : Nat) (hppT : pp ∉ T) (hppY : ∀ x ∈ T, x.rel d ≠ pp) (hpp : 0 < G' → Vb.realK k pp = true)
    (hO : ∀ q, q ∉ T → (∀ x ∈ T, x.rel d ≠ q) → (Vb.realK k q = true → Va.realK k q = true) ∧
        (Vb.realK k q = true → Va.w q + (if q = pp then G' else 0) ≤ Vb.w q)) :
    AVK k T.length (3 * T.length + G') Va Vb := by
  intro u L hu hLn hLa hLb
  have hYn := map_rel_nodup d hTn
  have hTL : ∀ x ∈ T, x ∈ L := fun x hx => hLa x (by
    exact real_ne_air _ _ (realK_real (hT x hx).1))
  have hYL : ∀ y ∈ T.map (fun x => x.rel d), y ∈ L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hLb _ (real_ne_air _ _ (realK_real (hY x hx).1))
  generalize hYdef : T.map (fun x => x.rel d) = Y at hYn hYL
  have hYmem : ∀ q, q ∈ Y ↔ ∃ x ∈ T, x.rel d = q := by
    intro q; rw [← hYdef]; simp
  have hYlen : Y.length = T.length := by rw [← hYdef]; simp
  -- the ideal real indicator
  let ra : Pos → Int := fun q => if Va.realK k q then 1 else 0
  let rb : Pos → Int := fun q => if Vb.realK k q then 1 else 0
  let rf : Pos → Int := fun q => if q ∈ Y then 1 else if q ∈ T then 0 else ra q
  have hra_T : ∀ q ∈ T, ra q = 1 := fun q hq => by simp [ra, (hT q hq).1]
  have hra_Y : ∀ q, q ∈ Y → q ∉ T → ra q = 0 := by
    intro q hq hqT
    obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hq
    rcases hCl x hx with h | h
    · simp [ra, h]
    · exact absurd h hqT
  have hrf_le : ∀ q ∈ L, rb q ≤ rf q := by
    intro q _
    by_cases hqY : q ∈ Y
    · simp [rf, hqY, rb]; split <;> omega
    · by_cases hqT : q ∈ T
      · have hv := hV q hqT (fun x' hx' h => hqY ((hYmem q).2 ⟨x', hx', h⟩))
        simp [rf, hqY, hqT, rb, hv]
      · have ho := hO q hqT (fun x hx h => hqY ((hYmem q).2 ⟨x, hx, h⟩))
        simp only [rf, hqY, hqT, if_false, rb, ra]
        by_cases h : Vb.realK k q = true
        · simp [h, ho.1 h]
        · simp [h]; split <;> omega
  have hrf_diff : ∀ q ∈ L, rf q - ra q = (if q ∈ Y then 1 else 0) - (if q ∈ T then 1 else 0) := by
    intro q _
    by_cases hqY : q ∈ Y <;> by_cases hqT : q ∈ T
    · simp [rf, hqY, hqT, hra_T q hqT]
    · simp [rf, hqY, hqT, hra_Y q hqY hqT]
    · simp [rf, hqY, hqT, hra_T q hqT]
    · simp [rf, hqY, hqT]
  have hsum_diff : sumL L (fun q => rf q - ra q) = 0 := by
    rw [sumL_congr hrf_diff, sumL_sub]
    have e1 := sumL_mem L hLn Y hYn hYL (fun _ => 1)
    have e2 := sumL_mem L hLn T hTn hTL (fun _ => 1)
    rw [e1, e2, sumL_len, sumL_len, hYlen]; omega
  have hsum_rf : sumL L rf = sumL L ra := by
    have := sumL_sub L rf ra
    omega
  have hcnt_a : (cntK k L Va : Int) = sumL L ra := cntK_eq k L Va
  have hcnt_b : (cntK k L Vb : Int) = sumL L rb := cntK_eq k L Vb
  have hle : sumL L rb ≤ sumL L rf := sumL_le hrf_le
  refine ⟨by omega, fun he => ?_⟩
  have heq : ∀ q ∈ L, rb q = rf q := by
    apply sumL_eq_of_le hrf_le
    omega
  have hmapsum : ∀ (g : Pos → Int), sumL Y g = sumL T (fun x => g (x.rel d)) := by
    intro g; rw [← hYdef]; exact sumL_map T _ g
  have hpb : ∀ q, (if Vb.realK k q then dot u q else 0) = rb q * dot u q := by
    intro q; by_cases h : Vb.realK k q = true <;> simp [rb, h]
  have hpa : ∀ q, (if Va.realK k q then dot u q else 0) = ra q * dot u q := by
    intro q; by_cases h : Va.realK k q = true <;> simp [ra, h]
  have hphi_b : phiK k L u Vb = sumL L (fun q => rf q * dot u q) := by
    rw [phiK_eq k, sumL_congr (fun q _ => hpb q)]
    exact sumL_congr (fun q hq => by rw [heq q hq])
  have hphi_a : phiK k L u Va = sumL L (fun q => ra q * dot u q) := by
    rw [phiK_eq k, sumL_congr (fun q _ => hpa q)]
  have hpt : ∀ q ∈ L, rf q * dot u q = ra q * dot u q +
      ((if q ∈ Y then dot u q else 0) - (if q ∈ T then dot u q else 0)) := by
    intro q hq
    have e : rf q = ra q + ((if q ∈ Y then 1 else 0) - (if q ∈ T then 1 else 0)) := by
      have := hrf_diff q hq; omega
    rw [e]
    by_cases hqY : q ∈ Y <;> by_cases hqT : q ∈ T <;> simp [hqY, hqT, Int.add_mul, Int.sub_mul]
  have hphi_diff : sumL L (fun q => rf q * dot u q) = sumL L (fun q => ra q * dot u q) +
      (sumL T (fun x => dot u (x.rel d)) - sumL T (fun x => dot u x)) := by
    rw [sumL_congr hpt, sumL_add, sumL_sub,
      sumL_mem L hLn Y hYn hYL (dot u), sumL_mem L hLn T hTn hTL (dot u), hmapsum]
  have hdot : sumL T (fun x => dot u (x.rel d)) ≤ sumL T (fun x => dot u x) + T.length := by
    have := sumL_le (L := T) (f := fun x => dot u (x.rel d)) (g := fun x => dot u x + 1)
      (fun x _ => dot_rel u hu x d)
    rw [sumL_add, show sumL T (fun _ => (1 : Int)) = T.length by rw [sumL_len]; omega] at this
    exact this
  -- weights
  let wa : Pos → Int := fun q => (Va.w q : Int)
  let wb : Pos → Int := fun q => (Vb.w q : Int)
  have hpot_pt : ∀ q ∈ L, rb q * wb q ≥ ra q * wa q + 3 * (if q ∈ Y then 1 else 0) + (if q = pp then (G' : Int) else 0) := by
    intro q _
    have hq := heq q ‹_›
    by_cases hqY : q ∈ Y
    · have hne : q ≠ pp := by
        obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hqY
        exact hppY x hx
      obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hqY
      have h1 := hY x hx
      have h0 : ra (x.rel d) * wa (x.rel d) = 0 := by
        by_cases hqT : x.rel d ∈ T
        · have := (hT _ hqT).2; simp [wa, this]
        · simp [hra_Y _ hqY hqT]
      have e1 : rb (x.rel d) = 1 := by simp [rb, h1.1]
      simp [e1, wb, wa, h1.2, hqY, hne] at h0 ⊢
      omega
    · by_cases hqT : q ∈ T
      · have h0 : wa q = 0 := by have := (hT _ hqT).2; simp [wa, this]
        have hne : q ≠ pp := fun h => hppT (h ▸ hqT)
        have : rb q = 0 := by rw [hq]; simp [rf, hqY, hqT]
        simp [this, h0, hqY, hne]
      · have : rb q = ra q := by rw [hq]; simp [rf, hqY, hqT]
        have ho := hO q hqT (fun x hx h => hqY ((hYmem q).2 ⟨x, hx, h⟩))
        simp only [hqY, if_false, this, Int.mul_zero, Int.add_zero]
        by_cases hr : Vb.realK k q = true
        · have h1 : ra q = 1 := by simp [ra, ho.1 hr]
          have h2 := ho.2 hr
          by_cases hqp : q = pp
          · rw [if_pos hqp] at h2 ⊢
            simp only [h1, wa, wb, Int.one_mul]; exact_mod_cast h2
          · rw [if_neg hqp] at h2 ⊢
            simp only [h1, wa, wb, Int.one_mul, Int.add_zero, Nat.add_zero] at h2 ⊢; exact_mod_cast h2
        · have : ra q = 0 := by
            have : rb q = 0 := by simp [rb, hr]
            omega
          by_cases hqp : q = pp
          · subst hqp
            have : G' = 0 := by
              by_cases hG : 0 < G'
              · exact absurd (hpp hG) hr
              · omega
            simp [*]
          · simp [this, hqp]
  have hpot : (3 * T.length + G' : Int) + sumL L (fun q => ra q * wa q) ≤ sumL L (fun q => rb q * wb q) := by
    have h1 := sumL_le (L := L) (f := fun q => ra q * wa q + 3 * (if q ∈ Y then 1 else 0) + (if q = pp then (G' : Int) else 0))
      (g := fun q => rb q * wb q) (fun q hq => hpot_pt q hq)
    have e3 : sumL L (fun q => 3 * (if q ∈ Y then (1 : Int) else 0)) = 3 * T.length := by
      rw [sumL_congr (g := fun q => if q ∈ Y then (3 : Int) else 0) (fun q _ => by
        by_cases h : q ∈ Y <;> simp [h]), sumL_mem L hLn Y hYn hYL (fun _ => 3), sumL_len, hYlen]
    have e4 : sumL L (fun q => if q = pp then (G' : Int) else 0) = G' := by
      by_cases hG : 0 < G'
      · have hpL : pp ∈ L := hLb pp (real_ne_air _ _ (realK_real (hpp hG)))
        rw [sumL_single L hLn pp hpL (fun _ => (G' : Int))]
      · have : G' = 0 := by omega
        subst this; simp [sumL_zero]
    rw [sumL_add, sumL_add, e3, e4] at h1
    omega
  have hpot_a : (potK k L Va : Int) = sumL L (fun q => ra q * wa q) := by
    rw [potK_eq k]; apply sumL_congr; intro q _; by_cases h : Va.realK k q = true <;> simp [ra, wa, h]
  have hpot_b : (potK k L Vb : Int) = sumL L (fun q => rb q * wb q) := by
    rw [potK_eq k]; apply sumL_congr; intro q _; by_cases h : Vb.realK k q = true <;> simp [rb, wb, h]
  constructor
  · have : phiK k L u Vb ≤ phiK k L u Va + T.length := by rw [hphi_b, hphi_a, hphi_diff]; omega
    exact this
  · omega


theorem AVK_of_Qs (k : BType → Bool) {a b : St} (h : Qs a b) : AVK k 0 0 a.view b.view := by
  have := AVK_pt k a.view b.view (Pos.mk 0 0 0) 0 (fun q hq => realK_of_cr (Va := a.view) (Vb := b.view) (h.2.2 q) (by simp [St.view, h.2.1 q]) hq)
    (fun q hq => by simp [Qs.w h (realK_real hq)]) (fun h => absurd h (by omega))
  exact this

end UM.Speed

/-! ## (from P2KShadow) -/
/-
  UM.Speed.P2KShadow : K-version of `mbCoreAV'` : the shadow push is accounted for every class k containing the
  pistons, with S_k = number of pushed blocks of class k.
-/

namespace UM.Speed
open UM

theorem realK_false_cls {k : BType → Bool} {V : View} {q : Pos} (h : k (V.blk q).btype = false) :
    V.realK k q = false := by
  unfold View.realK; rw [h]; simp

/-- [E4'] the corrected statement of E4: extra hypotheses `BeOK t` (block-entity map sanity; part of `Inv`)
    and `t.world p ≠ air` (p is the piston cell); the pusher conjunct is stated for a piston cell. -/
def MbCoreAVK' : Prop :=
  ∀ p dir sticky ext r (t : St), LiveMv t → BeOK t → t.world p ≠ .air → resolve t p dir ext = some (true, r) →
    ((mbCore p dir sticky ext r).run t).1 = true →
    let t' := ((mbCore p dir sticky ext r).run t).2
    (∀ k : BType → Bool, k .piston = true → k .stickyPiston = true →
      AVK k (r.toPush.filter (fun x => k (t.world x).btype)).length
        (3 * (r.toPush.filter (fun x => k (t.world x).btype)).length +
          (if ext && r.toPush != [] && (t.world p == .piston sticky dir true) then 3 else 0))
        t.view t'.view) ∧
    LiveMv t' ∧ BeOK t' ∧ t'.world p = t.world p ∧ t'.beAt p = t.beAt p ∧
    (∀ q, t'.world q ≠ .air → t.world q ≠ .air ∨ (t'.world q).isMoving = true) ∧
    (ext = true → r.toPush ≠ [] →
      (∀ e, t.world p = .piston sticky dir e → t'.view.w p = if e then 3 else 0) ∧
      (∀ e, (wr t' p (.piston sticky dir e)).view.w p = if e then 3 else 0))

theorem mbCoreAVK' : MbCoreAVK' := by
  intro p dir sticky ext r t hlive hok hpa hres hrun t'
  obtain ⟨hd0, hnd, hlen, hP, hstart, hcl⟩ := resolve_facts t p dir ext r hres
  have hpT : p ∉ r.toPush := fun h => (hP p h).2 rfl
  obtain ⟨hok', hWd, hBd, hWv, hWa, hBa, hWo, hBo⟩ := mbCore_spec p dir sticky ext r t hok hnd hpT t' rfl hrun
  generalize hpd : (if ext = true then dir else dir.opp) = pd at *
  have hpd1 : ext = true → pd = dir := fun he => by rw [← hpd]; simp [he]
  have hnmT : ∀ x ∈ r.toPush, ∀ s f, t.world x ≠ .moving s f := fun x hx => Pushed_nm (hP x hx).1
  have hdnm : ∀ x ∈ r.toPush, ∀ s f, t.world (x.rel pd) ≠ .moving s f := by
    intro x hx s f
    rcases hcl x hx with h | h
    · exact hnmT _ h s f
    · intro e; have : t.get (x.rel pd) = t.world (x.rel pd) := rfl
      rw [this] at h; rw [h] at e; cases e
  have hstartnm : ext = true → ∀ s f, t.world (p.rel dir) ≠ .moving s f := by
    intro he s f
    subst he
    rcases resolve_start t p dir r hres hd0 with h | h
    · intro e
      have hh : t.world (p.rel dir) = .air := isAir_eq _ h
      rw [hh] at e; cases e
    · exact Pushed_nm h s f
  have hchg : ∀ z, (t'.world z = t.world z ∧ t'.beAt z = t.beAt z) ∨ (∀ s f, t.world z ≠ .moving s f) := by
    intro z
    by_cases hz : z ∈ r.toPush
    · exact Or.inr (hnmT z hz)
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = z
    · obtain ⟨x, hx, rfl⟩ := hd
      exact Or.inr (hdnm x hx)
    by_cases ha : ext = true ∧ z = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      exact Or.inr (hstartnm he)
    · exact Or.inl ⟨hWo z hz (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩),
        hBo z (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)⟩
  have hzm : ∀ z, (t'.view.world z = t.view.world z ∧ t'.view.be z = t.view.be z) ∨
      (∀ s f, t.view.world z ≠ .moving s f) := by
    intro z
    rcases hchg z with ⟨h1, h2⟩ | h
    · left; exact ⟨h1, by simp only [St.view]; rw [h2]⟩
    · right; exact h
  have hbeDest : ∀ x ∈ r.toPush, t'.view.be (x.rel pd) = some ⟨t.world x, 0, ext, dir, false⟩ := by
    intro x hx
    simp only [St.view]; rw [hBd x hx]; rfl
  have hY : ∀ x ∈ r.toPush, t'.view.real (x.rel pd) = true ∧ t'.view.w (x.rel pd) = 3 := by
    intro x hx
    have hw : t'.view.world (x.rel pd) = .moving false dir := hWd x hx
    refine ⟨?_, ?_⟩
    · unfold View.real; rw [hw, hbeDest x hx]
      exact Pushed_real (hP x hx).1
    · unfold View.w; rw [hw, hbeDest x hx]; rfl
  have hV : ∀ x ∈ r.toPush, (∀ x' ∈ r.toPush, x'.rel pd ≠ x) → t'.view.real x = false := by
    intro x hx hnd'
    by_cases ha : ext = true ∧ x = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      unfold View.real
      show (match t'.world (p.rel dir) with
        | .moving .. => match (t'.beAt (p.rel dir)).map BE.v with
          | some b => realBS b.moved
          | none => false
        | st => realBS st) = false
      rw [hWa he, hBa he]; rfl
    · have := hWv x hx hnd' (fun he h => ha ⟨he, h⟩)
      unfold View.real
      show (match t'.world x with
        | .moving .. => match (t'.beAt x).map BE.v with
          | some b => realBS b.moved
          | none => false
        | st => realBS st) = false
      rw [this]; rfl
  have hppY : ∀ x ∈ r.toPush, x.rel pd ≠ p := by
    intro x hx h
    rcases hcl x hx with h' | h'
    · rw [h] at h'; exact hpT h'
    · rw [h] at h'; exact hpa h'
  have hparm : ext = true → p ≠ p.rel dir := fun _ h => rel_ne_self p dir 1 (by decide) h.symm
  have hVp : t'.world p = t.world p := hWo p hpT hppY (fun he h => hparm he h)
  have hBp : t'.beAt p = t.beAt p := hBo p hppY (fun he h => hparm he h)
  have hpush : ext = true → r.toPush ≠ [] → t.world p = .piston sticky dir true →
      t.view.w p = 0 ∧ t'.view.w p = 3 := by
    intro he hne hp
    have harm : p.rel dir ∈ r.toPush := by
      have := hstart hne
      rwa [if_pos he] at this
    have hz2 : p.rel dir 2 = (p.rel dir).rel pd := by rw [rel_two, hpd1 he]
    refine ⟨w_piston_nm t.view p sticky dir hp (fun s' f' => by rw [hz2]; exact hdnm _ harm s' f'), ?_⟩
    have hw : t'.view.world (p.rel dir 2) = .moving false dir := by
      show t'.world (p.rel dir 2) = _
      rw [hz2]; exact hWd _ harm
    have hb : t'.view.be (p.rel dir 2) = some ⟨t.world (p.rel dir), 0, true, dir, false⟩ := by
      rw [hz2, hbeDest _ harm, he]
    have := w_piston_mv t'.view p sticky dir (by show t'.world p = _; rw [hVp, hp]) false dir hw _ hb rfl rfl rfl
      (Pushed_real (hP _ harm).1)
    rw [this]; rfl
  have hwr : ext = true → r.toPush ≠ [] → ∀ e, (wr t' p (.piston sticky dir e)).view.w p = if e then 3 else 0 := by
    intro he hne e
    have harm : p.rel dir ∈ r.toPush := by
      have := hstart hne
      rwa [if_pos he] at this
    have hz2 : p.rel dir 2 = (p.rel dir).rel pd := by rw [rel_two, hpd1 he]
    have hne2 : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
    cases e
    · simp [View.w, St.view, wr, updFun]
    · have hw : (wr t' p (.piston sticky dir true)).view.world (p.rel dir 2) = .moving false dir := by
        show updFun t'.world p _ (p.rel dir 2) = _
        rw [updFun, if_neg hne2, hz2]; exact hWd _ harm
      have hb : (wr t' p (.piston sticky dir true)).view.be (p.rel dir 2) =
          some ⟨t.world (p.rel dir), 0, true, dir, false⟩ := by
        show (t'.beAt (p.rel dir 2)).map BE.v = _
        rw [hz2, hBd _ harm, he]; rfl
      have := w_piston_mv (wr t' p (.piston sticky dir true)).view p sticky dir
        (by show updFun t'.world p _ p = _; simp [updFun]) false dir hw _ hb rfl rfl rfl
        (Pushed_real (hP _ harm).1)
      rw [this]; rfl
  have hcI : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true ↔
      (ext = true ∧ r.toPush ≠ [] ∧ t.world p = .piston sticky dir true) := by
    simp [and_assoc]
  have hpp : ∀ G' : Nat, (G' = if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0) →
      0 < G' → t'.view.real p = true := by
    intro G' hG hG0
    by_cases hc : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true
    · obtain ⟨_, _, hp⟩ := hcI.1 hc
      show t'.view.real p = true
      rw [real_of_nonmoving _ _ (by show ∀ s f, t'.world p ≠ _; rw [hVp, hp]; intro s f h; cases h)]
      show realBS (t'.world p) = true
      rw [hVp, hp]; rfl
    · rw [if_neg hc] at hG; omega
  have harmR : ext = true → t'.view.real (p.rel dir) = false := by
    intro he
    unfold View.real
    show (match t'.world (p.rel dir) with
      | .moving .. => match (t'.beAt (p.rel dir)).map BE.v with
        | some b => realBS b.moved
        | none => false
      | st => realBS st) = false
    rw [hWa he, hBa he]; rfl
  have hO : ∀ q, q ∉ r.toPush → (∀ x ∈ r.toPush, x.rel pd ≠ q) →
      (t'.view.real q = true → t.view.real q = true) ∧
      (t'.view.real q = true → t.view.w q +
        (if q = p then (if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0) else 0)
          ≤ t'.view.w q) := by
    intro q hqT hqd
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      have := harmR he
      exact ⟨fun h => (by rw [this] at h; cases h), fun h => (by rw [this] at h; cases h)⟩
    · have h1 := hWo q hqT hqd (fun he h => ha ⟨he, h⟩)
      have h2 := hBo q hqd (fun he h => ha ⟨he, h⟩)
      have hv : t'.view.world q = t.view.world q ∧ t'.view.be q = t.view.be q :=
        ⟨h1, by simp only [St.view]; rw [h2]⟩
      refine ⟨fun h => by rw [← real_congr _ _ q hv.1 hv.2]; exact h, fun h => ?_⟩
      have hm := w_mono t.view t'.view q hv hzm
      by_cases hq : q = p
      · subst hq
        rw [if_pos rfl]
        by_cases hc : (ext && r.toPush != [] && (t.world q == .piston sticky dir true)) = true
        · obtain ⟨he, hne, hp⟩ := hcI.1 hc
          have := hpush he hne hp
          rw [if_pos hc]; omega
        · rw [if_neg hc]; omega
      · rw [if_neg hq]; omega
  refine ⟨?_, ?_, hok', hVp, hBp, ?_, fun hext hne => ⟨?_, hwr hext hne⟩⟩
  · intro k hk1 hk2
    have hdblk : ∀ x ∈ r.toPush, t'.view.blk (x.rel pd) = t.world x := by
      intro x hx
      have hw : t'.view.world (x.rel pd) = .moving false dir := hWd x hx
      unfold View.blk; rw [hw, hbeDest x hx]
    have hTnm : ∀ x ∈ r.toPush, t.view.blk x = t.world x := fun x hx =>
      blk_nm t.view x (fun s f => hnmT x hx s f)
    have hblkeq : ∀ q, q ∉ r.toPush → (∀ x ∈ r.toPush, x.rel pd ≠ q) → t'.view.real q = true →
        t.view.blk q = t'.view.blk q := by
      intro q hqT hqd hr
      by_cases ha : ext = true ∧ q = p.rel dir
      · obtain ⟨he, rfl⟩ := ha; rw [harmR he] at hr; cases hr
      · have h1 := hWo q hqT hqd (fun he h => ha ⟨he, h⟩)
        have h2 := hBo q hqd (fun he h => ha ⟨he, h⟩)
        have hv1 : t'.view.world q = t.view.world q := h1
        have hv2 : t'.view.be q = t.view.be q := by simp only [St.view]; rw [h2]
        unfold View.blk; rw [hv1, hv2]
    have hnk_of : ∀ x ∈ r.toPush, (∀ x' ∈ r.toPush.filter (fun x => k (t.world x).btype), x'.rel pd ≠ x.rel pd) →
        k (t.world x).btype = false := by
      intro x hx hnd'
      cases hh : k (t.world x).btype
      · rfl
      · exact absurd rfl (hnd' x (List.mem_filter.2 ⟨hx, by simpa using hh⟩))
    exact acq_moveK k t.view t'.view (r.toPush.filter (fun x => k (t.world x).btype)) pd
      (List.Pairwise.filter _ hnd)
      (fun x hx => by
        obtain ⟨hxT, hxk⟩ := List.mem_filter.1 hx
        have hxk' : k (t.world x).btype = true := by simpa using hxk
        exact ⟨realK_of (Pushed_realV _ _ (hP x hxT).1) (by rw [hTnm x hxT]; exact hxk'),
          Pushed_w0 _ _ (hP x hxT).1⟩)
      (fun x hx => by
        obtain ⟨hxT, hxk⟩ := List.mem_filter.1 hx
        rcases hcl x hxT with h | h
        · by_cases hk' : k (t.world (x.rel pd)).btype = true
          · right; exact List.mem_filter.2 ⟨h, by simpa using hk'⟩
          · left; exact realK_false_cls (by rw [hTnm _ h]; simpa using hk')
        · left
          have h' : t.view.world (x.rel pd) = .air := h
          simp [View.realK, Ret.real_air h'])
      (fun x hx => by
        obtain ⟨hxT, hxk⟩ := List.mem_filter.1 hx
        refine ⟨realK_of (hY x hxT).1 (by rw [hdblk x hxT]; simpa using hxk), (hY x hxT).2⟩)
      (fun x hx hnd' => by
        obtain ⟨hxT, _⟩ := List.mem_filter.1 hx
        by_cases hex : ∃ x' ∈ r.toPush, x'.rel pd = x
        · obtain ⟨x', hx', rfl⟩ := hex
          have hnk := hnk_of x' hx' hnd'
          exact realK_false_cls (by rw [hdblk x' hx']; exact hnk)
        · have := hV x hxT (fun x' hx' h => hex ⟨x', hx', h⟩)
          simp [View.realK, this])
      p (if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0)
      (fun h => hpT (List.mem_filter.1 h).1)
      (fun x hx => hppY x (List.mem_filter.1 hx).1)
      (fun hG => by
        have hr := hpp _ rfl hG
        refine realK_of hr ?_
        have hc : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true := Classical.byContradiction fun hc => by rw [if_neg hc] at hG; omega
        obtain ⟨_, _, hp⟩ := hcI.1 hc
        rw [blk_nm _ _ (by show ∀ s f, t'.world p ≠ _; rw [hVp, hp]; intro s f h; cases h)]
        show k (t'.world p).btype = true
        rw [hVp, hp]; cases sticky <;> simp [BS.btype, hk1, hk2])
      (fun q hqT hqd => by
        by_cases hA : ∃ x ∈ r.toPush, x.rel pd = q
        · obtain ⟨x, hx, rfl⟩ := hA
          have hnk := hnk_of x hx (fun x' hx' => hqd x' hx')
          have : t'.view.realK k (x.rel pd) = false := realK_false_cls (by rw [hdblk x hx]; exact hnk)
          exact ⟨fun h => (by rw [this] at h; cases h), fun h => (by rw [this] at h; cases h)⟩
        · by_cases hqT' : q ∈ r.toPush
          · have := hV q hqT' (fun x' hx' h => hA ⟨x', hx', h⟩)
            have h2 : t'.view.realK k q = false := by simp [View.realK, this]
            exact ⟨fun h => (by rw [h2] at h; cases h), fun h => (by rw [h2] at h; cases h)⟩
          · have hqd' : ∀ x ∈ r.toPush, x.rel pd ≠ q := fun x hx h => hA ⟨x, hx, h⟩
            have hO0 := hO q hqT' hqd'
            refine ⟨fun h => realK_of (hO0.1 (realK_real h)) ?_, fun h => ?_⟩
            · rw [hblkeq q hqT' hqd' (realK_real h)]; exact realK_cls h
            · exact hO0.2 (realK_real h))
  · intro q hq
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = q
    · obtain ⟨x, hx, rfl⟩ := hd
      rw [hWd x hx]; rfl
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      rw [hWa he]; rfl
    have h2 := hBo q (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)
    rw [h2] at hq
    have hm := hlive q hq
    have hqT : q ∉ r.toPush := fun h => by
      cases hh : t.world q with
      | moving s f => exact hnmT q h s f hh
      | _ => rw [hh] at hm; cases hm
    rw [hWo q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)]
    exact hm
  · intro q hq
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = q
    · obtain ⟨x, hx, rfl⟩ := hd
      right; rw [hWd x hx]; rfl
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      right; rw [hWa he]; rfl
    by_cases hqT : q ∈ r.toPush
    · exfalso; apply hq
      exact hWv q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)
    · left
      rw [← hWo q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)]
      exact hq
  · intro e hpe
    by_cases hp : e = true
    · subst hp
      exact (hpush hext hne hpe).2
    · have : e = false := by simpa using hp
      subst this
      simp [View.w, St.view, hVp, hpe]

end UM.Speed

/-! ## (from P2KEv) -/
/-
  UM.Speed.P2KEv : K-versions of the small event-level lemmas of P2Ev, and the per-event interface.
-/

namespace UM.Speed
open UM

/-- classes containing the pistons -/
def PK (k : BType → Bool) : Prop := k .piston = true ∧ k .stickyPiston = true

theorem sumK_nil (k : BType → Bool) : sumK k [] = 0 := rfl

theorem pk_cls {k : BType → Bool} (h : PK k) (sticky : Bool) (f : Dir) (e : Bool) :
    k (BS.piston sticky f e).btype = true := by
  cases sticky <;> simp [BS.btype, h.1, h.2]

/-- the per-event interface (K version of EvFactI). -/
def EvFactKI (I : St → Prop) : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → I s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none →
    zeroTicks (triggerEvent k st p b0 b1 |>.run s).2 = zeroTicks s →
    ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk →
      AcctK kk (sumK kk M) M.length 0 s (triggerEvent k st p b0 b1 |>.run s).2

theorem acctK_of_qs (kk : BType → Bool) {a b : St} (h : Qs a b) : AcctK kk 0 0 0 a b :=
  (AcqK_iff kk 0 0 a b).2 (by simpa using Qs.acqK0 kk h)

theorem acctK_refl (kk : BType → Bool) (a : St) : AcctK kk 0 0 0 a a :=
  (AcqK_iff kk 0 0 a a).2 (by simpa using AcqK.refl kk a)

theorem movesOK_nil : MovesOK [] := fun _ h => by cases h

theorem evK_nil {s b : St} (h : ∀ kk : BType → Bool, AcctK kk 0 0 0 s b) :
    ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk → AcctK kk (sumK kk M) M.length 0 s b :=
  ⟨[], movesOK_nil, fun kk _ => h kk⟩

theorem acq_editK {t t' : St} {p : Pos} {st : BS} (k : BType → Bool) (G : Nat) (h : Qs (wr t p st) t')
    (hF : Frame t t') (hp0 : NC t.view p)
    (hp : t'.view.realK k p = true → t.view.realK k p = true ∧ t.view.w p + G ≤ t'.view.w p)
    (hG : 0 < G → t'.view.realK k p = true) : AcqK k 0 G t t' :=
  AcqK_of_AVK hF (AVK_edit k t.view t'.view p G (hcr_of_wr h) hp0 hp hG)

theorem ev_recheckK (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (s : St)
    (hst : s.world p = BS.piston sticky dir e)
    (hres : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2.oos = none)
    (hfr : Frame s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2)
    (kk : BType → Bool) (hk : PK kk) :
    AcctK kk 0 0 0 s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 := by
  have hdef : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 =
      ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 := rfl
  rw [hdef] at hres hfr ⊢
  cases n with
  | zero =>
    exfalso
    rw [setBlock.eq_1] at hres
    have h2 := outOfFuel_oos (α := Bool) s
    rw [hres] at h2; simp at h2
  | succ m =>
    have hb : (s.world p).hasBE = false := by rw [hst]; rfl
    rcases setBlock_spec m .pistonRecheck p (BS.piston sticky dir true) 2 512 s hb (fun h => by simp [BS.hasBE] at h) with h | h
    · exfalso; rw [hres] at h; simp at h
    · generalize ((setBlock (m+1) .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 = t' at h hfr ⊢
      refine (AcqK_iff kk 0 0 s _).2 ?_
      have hnc : NC s.view p := by
        intro s' f' h'; exact absurd h' (by simp [St.view, hst])
      have hreal : s.view.real p = true := pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst)
      have hblk : s.view.blk p = BS.piston sticky dir e :=
        (blk_nm s.view p (by intro a b h'; simp [St.view, hst] at h')).trans (by simpa [St.view] using hst)
      have hrealK : s.view.realK kk p = true := realK_of hreal (by rw [hblk]; exact pk_cls hk sticky dir e)
      have := acq_editK (t := s) (t' := t') (p := p) (st := BS.piston sticky dir true) kk 0 h hfr hnc
        (fun hr => ⟨hrealK, ?_⟩) (fun h => absurd h (by omega))
      · simpa using this
      · cases e
        · have : s.view.w p = 0 := by
            apply w_zero_of
            · intro a b h'; simp [St.view, hst] at h'
            · intro a b h'; simp [St.view, hst] at h'
          omega
        · have hCRp : CR (s.view.world p) (t'.view.world p) := by
            have := h.2.2 p
            simpa [wr, updFun, hst, St.view] using this
          have hbep : s.view.be p = t'.view.be p := by
            have := h.2.1 p
            simp only [St.view]; rw [this]; rfl
          have hz : ∀ z, (CR (s.view.world z) (t'.view.world z) ∧ s.view.be z = t'.view.be z) ∨ NC s.view z := by
            intro z
            by_cases hzp : z = p
            · subst hzp; exact Or.inl ⟨hCRp, hbep⟩
            · exact Or.inl (hcr_of_wr h z hzp)
          have := (cr_cell2K kk p hCRp hbep hz).2 hr
          omega


def ExtFactK : Prop :=
  ∀ n sticky dir e p b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = true →
    (pistonEv n sticky dir p 0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p 0 b1 |>.run s).2 = zeroTicks s →
    ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk →
      AcctK kk (sumK kk M) M.length 0 s (pistonEv n sticky dir p 0 b1 |>.run s).2

end UM.Speed

/-! ## (from P2KExt) -/
/-
  UM.Speed.P2KExt : the piston extension event for the class accounting (K version of `extFrom'`).
-/

namespace UM.Speed
open UM

theorem extFromK' : QsSetBlock → MbSplit → MbCoreAVK' → ExtFactK := by
  intro hQ hM hA n sticky dir e p b1 s hst hinv hh hoos hsig hres hz
  have hLs : LiveMv s := liveMv_of_inv hinv
  have hBe : BeOK s := ⟨hinv.mapSize, fun p id h hr => (hinv.mapLive p id h hr).1⟩
  have hpa : s.world p ≠ .air := by rw [hst]; intro h; cases h
  rw [run_pistonEv_ext n sticky dir p b1 s hsig] at hres ⊢
  have hFin : Frame ((moveBlocks n p dir sticky true).run s).2
      (if ((moveBlocks n p dir sticky true).run s).1 = true then
        ((setBlock n .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run
          ((moveBlocks n p dir sticky true).run s).2)
       else (false, ((moveBlocks n p dir sticky true).run s).2)).2 := by
    split
    · exact frame_sb n _ _ _ _ _ _
    · exact frame_refl _
  have hFm := frame_mb n p dir sticky true s
  have hoosM : ((moveBlocks n p dir sticky true).run s).2.oos = none :=
    oos_back hFin hres
  cases n with
  | zero =>
    exfalso
    have h0 : moveBlocks 0 p dir sticky true = outOfFuel := by rw [moveBlocks.eq_1]
    have h2 := outOfFuel_oos (α := Bool) s
    rw [← h0] at h2
    rw [hoosM] at h2; simp at h2
  | succ m =>
    rcases hM m p dir sticky true s hLs with h | ⟨hb, hq⟩ | ⟨hb, t1, r, hq1, hext, hl1, hres1, hmc, hq2⟩
    · rw [hoosM] at h; simp at h
    · rw [if_neg (by simp [hb])] at hres ⊢
      exact evK_nil (fun kk => acctK_of_qs kk hq)
    · rw [if_pos hb] at hres ⊢
      have ht1 : t1 = s := hext rfl
      rw [ht1] at hres1 hmc hq2
      have hdef : ∀ x : St, ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run x).2 =
          ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run x).2 := fun _ => rfl
      rw [hdef] at hres ⊢
      obtain ⟨hAV0, hLI, -, hIw, hIbe, hsupp, hwf⟩ := hA p dir sticky true r s hLs hBe hpa hres1 hmc
      obtain ⟨-, -, hlen, -, -, -⟩ := resolve_facts s p dir true r hres1
      refine ⟨if r.toPush = [] then [] else [r.toPush.map s.get], ?_, ?_⟩
      · intro m hm
        by_cases hS : r.toPush = []
        · rw [if_pos hS] at hm; cases hm
        · rw [if_neg hS] at hm
          have : m = r.toPush.map s.get := List.mem_singleton.1 hm
          subst this
          refine ⟨fun h => hS (List.map_eq_nil_iff.1 h), by simpa using hlen⟩
      intro kk hk
      have hAV := hAV0 kk hk.1 hk.2
      generalize hI : ((mbCore p dir sticky true r).run s).2 = I at *
      generalize hMs : ((moveBlocks (m+1) p dir sticky true).run s).2 = Ms at *
      have hbe : (Ms.world p).hasBE = false := by
        cases hne' : (Ms.world p).hasBE
        · rfl
        · exfalso
          have := CR_hasBE' (hq2.2.2 p) hne'
          rw [hIw, hst] at this
          rw [← this] at hne'
          simp [BS.hasBE] at hne'
      have hvac : (BS.piston sticky dir true).hasBE = true → Ms.beAt p = none := by
        intro h; simp [BS.hasBE] at h
      rcases hQ m .pistonExtended p (BS.piston sticky dir true) 67 512 I Ms hq2 hLI hbe hvac with h | hq3
      · rw [hres] at h; simp at h
      · generalize hF : ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run Ms).2 = F at *
        have hFMF : Frame Ms F := by rw [← hF]; exact frame_sb _ _ _ _ _ _ _
        have hFall : Frame s F := frame_trans hFm hFMF
        have hIp : I.world p = BS.piston sticky dir e := by rw [hIw, hst]
        have hnm : ∀ s' f', I.view.world p ≠ .moving s' f' := by
          intro s' f' h; have : I.world p = _ := h; rw [hIp] at this; cases this
        have hwrp : (wr I p (BS.piston sticky dir true)).view.world p = BS.piston sticky dir true := by
          simp [wr, updFun, St.view]
        have hrealwr : (wr I p (BS.piston sticky dir true)).view.real p = true :=
          pw_real_piston sticky dir true _ p hwrp
        have hcr : ∀ q, q ≠ p → CR (I.view.world q) ((wr I p (BS.piston sticky dir true)).view.world q) ∧
            I.view.be q = (wr I p (BS.piston sticky dir true)).view.be q := by
          intro q hq
          refine ⟨?_, rfl⟩
          have : (wr I p (BS.piston sticky dir true)).view.world q = I.view.world q := by
            simp [wr, updFun, St.view, hq]
          rw [this]; exact CR_refl _
        have hNC : NC I.view p := by
          intro s' f' h; exact absurd h (hnm s' f')
        have hRealI : I.view.real p = true := pw_real_piston sticky dir e _ p (by simpa [St.view] using hIp)
        have hKI : I.view.realK kk p = true := realK_of hRealI (by
          rw [blk_nm I.view p hnm]; show kk (I.world p).btype = true; rw [hIp]; exact pk_cls hk _ _ _)
        have hKwr : (wr I p (BS.piston sticky dir true)).view.realK kk p = true := realK_of hrealwr (by
          rw [blk_nm _ p (by rw [hwrp]; intro s f h; cases h), hwrp]; exact pk_cls hk _ _ _)
        have hW : ∃ G2, AVK kk 0 G2 I.view (wr I p (BS.piston sticky dir true)).view ∧
            ((if (true && r.toPush != [] && s.world p == BS.piston sticky dir true) = true then 3 else 0)
              + G2 = 3 * (if r.toPush = [] then 0 else 1)) := by
          by_cases hS : r.toPush = []
          · refine ⟨0, AVK_edit kk _ _ p 0 hcr hNC (fun _ => ⟨hKI, ?_⟩) (fun h => absurd h (by omega)), ?_⟩
            · cases e
              · have : I.view.w p = 0 := by
                  apply w_zero_of
                  · exact hnm
                  · intro a b h; have : I.world p = _ := h; rw [hIp] at this; cases this
                omega
              · rw [wr_self_view I p _ (by rw [hIp])]; exact Nat.le_refl _; 
            · simp [hS]
          · have hSne : r.toPush.length ≠ 0 := fun h => hS (List.length_eq_zero_iff.1 h)
            obtain ⟨hw1', hw2⟩ := hwf rfl hS
            have hw1 := hw1' e hst
            have h3 := hw2 true
            cases e
            · refine ⟨3, AVK_edit kk _ _ p 3 hcr hNC (fun _ => ⟨hKI, ?_⟩) (fun _ => hKwr), ?_⟩
              · have h3' : (wr I p (BS.piston sticky dir true)).view.w p = 3 := by simpa using h3
                rw [h3']; simp [hst] at hw1; omega
              · simp [hst, hS]
            · refine ⟨0, AVK_edit kk _ _ p 0 hcr hNC (fun _ => ⟨hKI, ?_⟩) (fun h => absurd h (by omega)), ?_⟩
              · have h3' : (wr I p (BS.piston sticky dir true)).view.w p = 3 := by simpa using h3
                rw [h3']; simp [hst] at hw1; omega
              · simp [hst, hS]
        obtain ⟨G2, hW1, hG⟩ := hW
        have hW2 : AVK kk 0 0 (wr I p (BS.piston sticky dir true)).view F.view := AVK_of_Qs kk hq3
        have hsupp1 : ∀ q, (wr I p (BS.piston sticky dir true)).view.world q ≠ .air →
            I.view.world q ≠ .air ∨ F.view.world q ≠ .air := by
          intro q hq
          by_cases hqp : q = p
          · subst hqp; left; show I.world q ≠ _; rw [hIp]; intro h; cases h
          · left
            have : (wr I p (BS.piston sticky dir true)).view.world q = I.view.world q := by
              simp [wr, updFun, St.view, hqp]
            rwa [this] at hq
        have hIF := avCompK kk 0 G2 0 0 _ _ _ hW1 hW2 hsupp1
        have hsupp2 : ∀ q, I.view.world q ≠ .air → s.view.world q ≠ .air ∨ F.view.world q ≠ .air := by
          intro q hq
          rcases hsupp q hq with h | h
          · exact Or.inl h
          · right
            have hqp : q ≠ p := by
              intro hqp; subst hqp
              have : (I.world q).isMoving = true := h
              rw [hIp] at this; simp [BS.isMoving] at this
            have h1 : (wr I p (BS.piston sticky dir true)).world q = I.world q := by
              simp [wr, updFun, hqp]
            have h2 := CR_isMoving (hq3.2.2 q)
            rw [h1] at h2
            have : (F.world q).isMoving = true := by rw [← h2]; exact h
            exact moving_ne_air this
        have hAll := avCompK kk _ _ _ _ _ _ _ hAV hIF hsupp2
        have hacq := AcqK_of_AVK hFall hAll
        have hsumM : sumK kk (if r.toPush = [] then [] else [r.toPush.map s.get]) =
            (r.toPush.filter (fun x => kk (s.world x).btype)).length := by
          by_cases hS : r.toPush = []
          · simp [hS, sumK]
          · rw [if_neg hS]
            simp [sumK, List.filter_map, Function.comp_def, St.get]
        have hlenM : (if r.toPush = [] then [] else [r.toPush.map s.get] : List (List BS)).length =
            (if r.toPush = [] then 0 else 1) := by
          by_cases hS : r.toPush = [] <;> simp [hS]
        rw [AcqK_iff, hsumM, hlenM]
        refine (hacq.mono (G' := 3 * ((r.toPush.filter (fun x => kk (s.world x).btype)).length +
          (if r.toPush = [] then 0 else 1))) (by omega)).relaxS (by omega)


end UM.Speed

/-! ## (from P2KLoop) -/
/-
  UM.Speed.P2KLoop : the block-event loop with move records (K version of `p2Spec_ofI`).
-/

namespace UM.Speed
open UM

theorem p2SpecK_ofI (I : St → Prop) (hevI : ∀ (s : St) (rest : List BEvent), I s → I { s with events := rest })
    (hE : EvFactKI I) (hI : EvInvI I) :
    ∀ n (s : St), I s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
      ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk → AcctK kk (sumK kk M) M.length 0 s (ph2 n s) := by
  intro n
  induction n with
  | zero =>
    intro s _ _ hoos h2 _
    exfalso
    have : ph2 0 s = (setOos "fuel" |>.run s).2 := by
      show ((runBlockEvents 0).run s).2 = _
      rw [runBlockEvents.eq_1]
    rw [this] at h2
    unfold setOos at h2
    change (if s.oos.isNone = true then ({ s with oos := some "fuel" } : St) else s).oos = none at h2
    rw [hoos] at h2
    simp at h2
  | succ k ih =>
    intro s hinv hh hoos hoos2 hnz
    cases hev : s.events with
    | nil =>
      have : ph2 (k+1) s = s := by
        show ((runBlockEvents (k+1)).run s).2 = s
        rw [rbe_nil k s hev]
      rw [this]
      exact evK_nil (fun kk => acctK_refl kk s)
    | cons e rest =>
      have hrun : ph2 (k+1) s = ph2 k (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) := by
        show ((runBlockEvents (k+1)).run s).2 = ((runBlockEvents k).run _).2
        rw [rbe_cons k s e rest hev]
      generalize hs2 : (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) = s2 at hrun
      rw [hrun] at hoos2 hnz ⊢
      have hF1 : Frame s { s with events := rest } := frame_of_q ⟨rfl, rfl, rfl, rfl⟩
      have hFin := frameSpec.2.1 k s2
      have hzm := zeroTicks_mono hFin.1
      have hoos2' : s2.oos = none := by
        cases h' : s2.oos with
        | none => rfl
        | some x => exfalso; have := hFin.2.2 (by rw [h']; rfl); rw [hoos2] at this; simp at this
      have hnz' : zeroTicks (ph2 k s2) = zeroTicks s := hnz
      have hz1 : zeroTicks { s with events := rest } = zeroTicks s := rfl
      have main : I s2 ∧ s2.handling = true ∧ Frame s s2 ∧ zeroTicks s2 = zeroTicks s ∧
          ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk → AcqK kk (sumK kk M) (3 * (sumK kk M + M.length)) s s2 := by
        by_cases hc : (s.get e.pos).btype = e.type
        · rw [if_pos hc] at hs2
          have hF2 := frame_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
          rw [hs2] at hF2
          have hzm2 := zeroTicks_mono hF2.1
          have hnz2 : zeroTicks s2 = zeroTicks { s with events := rest } := by omega
          have hev1 := hE k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl (hevI s rest hinv) hh hoos
            (by rw [hs2]; exact hoos2') (by rw [hs2]; exact hnz2)
          rw [hs2] at hev1
          obtain ⟨M, hMok, hAc⟩ := hev1
          refine ⟨?_, ?_, frame_trans hF1 hF2, by omega, M, hMok, ?_⟩
          · have := hI k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl (hevI s rest hinv) hh hoos
              (by rw [hs2]; exact hoos2')
            rw [hs2] at this; exact this
          · have := hand_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
            rw [hs2] at this; rw [this]; exact hh
          · intro kk hk
            have hA1 : AcqK kk 0 0 s { s with events := rest } :=
              Qs.acqK0 kk (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl)
            have := AcqK.comp hA1 ((AcqK_iff kk _ _ _ _).1 (hAc kk hk)) hF1 hF2
            simpa using this
        · rw [if_neg hc] at hs2
          subst hs2
          refine ⟨hevI s rest hinv, hh, hF1, hz1, [], movesOK_nil, fun kk _ => ?_⟩
          simpa [sumK_nil] using (Qs.acqK0 kk (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl))
      obtain ⟨hi2, hh2, hF12, hz2, M1, hM1, hA1⟩ := main
      obtain ⟨M2, hM2, hA2⟩ := ih s2 hi2 hh2 hoos2' hoos2 (by unfold NZ; omega)
      refine ⟨M1 ++ M2, fun m hm => (List.mem_append.1 hm).elim (hM1 m) (hM2 m), fun kk hk => (AcqK_iff kk _ _ _ _).2 ?_⟩
      have := AcqK.comp (hA1 kk hk) ((AcqK_iff kk _ _ _ _).1 (hA2 kk hk)) hF12 hFin
      have e1 : sumK kk (M1 ++ M2) = sumK kk M1 + sumK kk M2 := by simp [sumK, List.map_append, List.sum_append]
      have e3 : 3 * (sumK kk M1 + M1.length) + 3 * (sumK kk M2 + M2.length) =
          3 * (sumK kk (M1 ++ M2) + (M1 ++ M2).length) := by rw [e1, List.length_append]; omega
      rw [e3] at this
      rw [e1]; simpa [e1] using this


end UM.Speed
