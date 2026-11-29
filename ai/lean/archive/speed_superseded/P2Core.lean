/-
  UM.Speed.P2Core : the pure accounting of a push: `AV` (view-level Acq) and the push core lemma.
-/
import UM.Speed.P2Acq
import UM.Speed.Resolve

namespace UM.Speed
open UM

def AV (S G : Nat) (Va Vb : View) : Prop :=
  ∀ (u : Vec) (L : List Pos), u.unit → L.Nodup → (∀ p, Va.world p ≠ .air → p ∈ L) →
    (∀ p, Vb.world p ≠ .air → p ∈ L) →
    cnt L Vb ≤ cnt L Va ∧
    (cnt L Vb = cnt L Va → phi L u Vb ≤ phi L u Va + S ∧ G + pot L Va ≤ pot L Vb)

theorem Acq_of_AV {S G : Nat} {a b : St} (hF : Frame a b) (h : AV S G a.view b.view) : Acq S G a b := by
  intro u L hu hc
  obtain ⟨hn, hna, ht⟩ := hc
  refine h u L hu hn hna ?_
  intro p hp
  by_cases he : b.world p = a.world p
  · exact hna p (by rw [← he]; exact hp)
  · exact ht p (hF.2.1 p he)

/-! ### sums over membership -/

theorem sumL_single (L : List Pos) (hn : L.Nodup) (y : Pos) (hy : y ∈ L) (f : Pos → Int) :
    sumL L (fun q => if q = y then f q else 0) = f y := by
  induction L with
  | nil => cases hy
  | cons a L ih =>
    rw [sumL_cons]
    obtain ⟨hna, hnl⟩ := List.nodup_cons.1 hn
    by_cases h : a = y
    · subst h
      have : sumL L (fun q => if q = a then f q else 0) = 0 := by
        have : ∀ q ∈ L, (if q = a then f q else 0) = 0 := by
          intro q hq; have : q ≠ a := fun h => hna (h ▸ hq); simp [this]
        rw [sumL_congr this]; simp [sumL, List.map_const']
      simp [this]
    · have hyL : y ∈ L := by
        rcases List.mem_cons.1 hy with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simp [h, ih hnl hyL]

theorem sumL_zero (L : List Pos) : sumL L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [sumL_cons, ih]; rfl

theorem sumL_mem (L : List Pos) (hn : L.Nodup) :
    ∀ (Y : List Pos), Y.Nodup → (∀ y ∈ Y, y ∈ L) → ∀ f : Pos → Int,
      sumL L (fun q => if q ∈ Y then f q else 0) = sumL Y f := by
  intro Y
  induction Y with
  | nil => intro _ _ f; simp only [List.not_mem_nil, if_false]; exact sumL_zero L
  | cons y Y ih =>
    intro hY hs f
    obtain ⟨hy, hYn⟩ := List.nodup_cons.1 hY
    have h1 : ∀ q ∈ L, (if q ∈ y :: Y then f q else 0) =
        (if q = y then f q else 0) + (if q ∈ Y then f q else 0) := by
      intro q _
      by_cases h : q = y
      · subst h; simp [hy]
      · by_cases h2 : q ∈ Y <;> simp [h, h2]
    rw [sumL_congr h1, sumL_add, sumL_single L hn y (hs y (List.mem_cons_self ..)) f,
      ih hYn (fun z hz => hs z (List.mem_cons_of_mem _ hz)) f, sumL_cons]

theorem dot_rel (u : Vec) (hu : u.unit) (x : Pos) (d : Dir) : dot u (x.rel d) ≤ dot u x + 1 := by
  obtain ⟨h1, h2, h3⟩ := hu
  unfold dot Pos.rel
  cases d <;> simp [Dir.step, Int.mul_add, Int.mul_neg, Int.mul_one, Int.mul_zero] <;> omega

theorem rel_inj (d : Dir) {x y : Pos} (h : x.rel d = y.rel d) : x = y := by
  cases x; cases y; cases d <;> simp [Pos.rel, Dir.step] at h <;> simp <;> omega

theorem map_rel_nodup (d : Dir) {T : List Pos} (hT : T.Nodup) : (T.map (fun x => x.rel d)).Nodup := by
  refine List.Pairwise.map _ (fun a b hab hh => hab (rel_inj d hh)) hT

theorem sumL_len (T : List Pos) (c : Int) : sumL T (fun _ => c) = c * T.length := by
  induction T with
  | nil => simp [sumL]
  | cons a T ih => rw [sumL_cons, ih]; simp [Int.mul_add]; omega

theorem Pushed_real {st : BS} (h : Pushed st = true) : realBS st = true := by
  cases st <;> simp_all [Pushed, realBS]

theorem Pushed_nm {st : BS} (h : Pushed st = true) : ∀ s f, st ≠ .moving s f := by
  intro s f e; subst e; simp [Pushed] at h

theorem Pushed_w0 (V : View) (p : Pos) (h : Pushed (V.world p) = true) : V.w p = 0 := by
  apply w_zero_of
  · intro s f e; exact Pushed_nm h s f e
  · intro s f e; rw [e] at h; simp [Pushed] at h

theorem Pushed_realV (V : View) (p : Pos) (h : Pushed (V.world p) = true) : V.real p = true := by
  rw [real_of_nonmoving V p (Pushed_nm h)]; exact Pushed_real h

theorem real_ne_air (V : View) (p : Pos) (h : V.real p = true) : V.world p ≠ .air := by
  intro e; unfold View.real at h; rw [e] at h; simp [realBS] at h

theorem sumL_map (T : List Pos) (φ : Pos → Pos) (g : Pos → Int) :
    sumL (T.map φ) g = sumL T (fun x => g (φ x)) := by
  induction T with
  | nil => rfl
  | cons a T ih => simp only [List.map_cons, sumL_cons, ih]

/-- The accounting of a push: S = |T| blocks, 3 weight units each. -/
theorem acq_move (Va Vb : View) (T : List Pos) (d : Dir) (hTn : T.Nodup)
    (hT : ∀ x ∈ T, Pushed (Va.world x) = true)
    (hCl : ∀ x ∈ T, Va.world (x.rel d) = .air ∨ x.rel d ∈ T)
    (hY : ∀ x ∈ T, Vb.real (x.rel d) = true ∧ Vb.w (x.rel d) = 3)
    (hV : ∀ x ∈ T, (∀ x' ∈ T, x'.rel d ≠ x) → Vb.real x = false)
    (hO : ∀ q, q ∉ T → (∀ x ∈ T, x.rel d ≠ q) → (Vb.real q = true → Va.real q = true) ∧
        (Vb.real q = true → Va.w q ≤ Vb.w q)) :
    AV T.length (3 * T.length) Va Vb := by
  intro u L hu hLn hLa hLb
  have hYn := map_rel_nodup d hTn
  have hTL : ∀ x ∈ T, x ∈ L := fun x hx => hLa x (by
    have := Pushed_realV Va x (hT x hx); exact real_ne_air _ _ this)
  have hYL : ∀ y ∈ T.map (fun x => x.rel d), y ∈ L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hLb _ (real_ne_air _ _ (hY x hx).1)
  generalize hYdef : T.map (fun x => x.rel d) = Y at hYn hYL
  have hYmem : ∀ q, q ∈ Y ↔ ∃ x ∈ T, x.rel d = q := by
    intro q; rw [← hYdef]; simp
  have hYlen : Y.length = T.length := by rw [← hYdef]; simp
  -- the ideal real indicator
  let ra : Pos → Int := fun q => if Va.real q then 1 else 0
  let rb : Pos → Int := fun q => if Vb.real q then 1 else 0
  let rf : Pos → Int := fun q => if q ∈ Y then 1 else if q ∈ T then 0 else ra q
  have hra_T : ∀ q ∈ T, ra q = 1 := fun q hq => by simp [ra, Pushed_realV Va q (hT q hq)]
  have hra_Y : ∀ q, q ∈ Y → q ∉ T → ra q = 0 := by
    intro q hq hqT
    obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hq
    rcases hCl x hx with h | h
    · have : Va.real (x.rel d) = false := by
        unfold View.real; rw [h]; simp [realBS]
      simp [ra, this]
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
        by_cases h : Vb.real q = true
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
  have hcnt_a : (cnt L Va : Int) = sumL L ra := cnt_eq L Va
  have hcnt_b : (cnt L Vb : Int) = sumL L rb := cnt_eq L Vb
  have hle : sumL L rb ≤ sumL L rf := sumL_le hrf_le
  refine ⟨by omega, fun he => ?_⟩
  have heq : ∀ q ∈ L, rb q = rf q := by
    apply sumL_eq_of_le hrf_le
    omega
  have hmapsum : ∀ (g : Pos → Int), sumL Y g = sumL T (fun x => g (x.rel d)) := by
    intro g; rw [← hYdef]; exact sumL_map T _ g
  have hpb : ∀ q, (if Vb.real q then dot u q else 0) = rb q * dot u q := by
    intro q; by_cases h : Vb.real q = true <;> simp [rb, h]
  have hpa : ∀ q, (if Va.real q then dot u q else 0) = ra q * dot u q := by
    intro q; by_cases h : Va.real q = true <;> simp [ra, h]
  have hphi_b : phi L u Vb = sumL L (fun q => rf q * dot u q) := by
    rw [phi_eq, sumL_congr (fun q _ => hpb q)]
    exact sumL_congr (fun q hq => by rw [heq q hq])
  have hphi_a : phi L u Va = sumL L (fun q => ra q * dot u q) := by
    rw [phi_eq, sumL_congr (fun q _ => hpa q)]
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
  have hpot_pt : ∀ q ∈ L, rb q * wb q ≥ ra q * wa q + 3 * (if q ∈ Y then 1 else 0) := by
    intro q _
    have hq := heq q ‹_›
    by_cases hqY : q ∈ Y
    · obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hqY
      have h1 := hY x hx
      have h0 : ra (x.rel d) * wa (x.rel d) = 0 := by
        by_cases hqT : x.rel d ∈ T
        · have := Pushed_w0 Va _ (hT _ hqT); simp [wa, this]
        · simp [hra_Y _ hqY hqT]
      have e1 : rb (x.rel d) = 1 := by simp [rb, h1.1]
      simp [e1, wb, wa, h1.2, hqY] at h0 ⊢
      omega
    · by_cases hqT : q ∈ T
      · have h0 : wa q = 0 := by have := Pushed_w0 Va _ (hT _ hqT); simp [wa, this]
        have : rb q = 0 := by rw [hq]; simp [rf, hqY, hqT]
        simp [this, h0, hqY]
      · have : rb q = ra q := by rw [hq]; simp [rf, hqY, hqT]
        have ho := hO q hqT (fun x hx h => hqY ((hYmem q).2 ⟨x, hx, h⟩))
        simp only [hqY, if_false, this, Int.mul_zero, Int.add_zero]
        by_cases hr : Vb.real q = true
        · have h1 : ra q = 1 := by simp [ra, ho.1 hr]
          simp [h1, wa, wb]; exact_mod_cast ho.2 hr
        · have : ra q = 0 := by
            have : rb q = 0 := by simp [rb, hr]
            omega
          simp [this]
  have hpot : (3 * T.length : Int) + sumL L (fun q => ra q * wa q) ≤ sumL L (fun q => rb q * wb q) := by
    have h1 := sumL_le (L := L) (f := fun q => ra q * wa q + 3 * (if q ∈ Y then 1 else 0))
      (g := fun q => rb q * wb q) (fun q hq => hpot_pt q hq)
    have e3 : sumL L (fun q => 3 * (if q ∈ Y then (1 : Int) else 0)) = 3 * T.length := by
      rw [sumL_congr (g := fun q => if q ∈ Y then (3 : Int) else 0) (fun q _ => by
        by_cases h : q ∈ Y <;> simp [h]), sumL_mem L hLn Y hYn hYL (fun _ => 3), sumL_len, hYlen]
    rw [sumL_add, e3] at h1
    omega
  have hpot_a : (pot L Va : Int) = sumL L (fun q => ra q * wa q) := by
    rw [pot_eq]; apply sumL_congr; intro q _; by_cases h : Va.real q = true <;> simp [ra, wa, h]
  have hpot_b : (pot L Vb : Int) = sumL L (fun q => rb q * wb q) := by
    rw [pot_eq]; apply sumL_congr; intro q _; by_cases h : Vb.real q = true <;> simp [rb, wb, h]
  constructor
  · have : phi L u Vb ≤ phi L u Va + T.length := by rw [hphi_b, hphi_a, hphi_diff]; omega
    exact this
  · omega

/-- pointwise accounting: no real cell appears, weights of surviving real cells do not drop,
    and the cell `p` gains `G`. -/
theorem AV_pt (Va Vb : View) (p : Pos) (G : Nat)
    (h1 : ∀ q, Vb.real q = true → Va.real q = true)
    (h2 : ∀ q, Vb.real q = true → Va.w q + (if q = p then G else 0) ≤ Vb.w q)
    (h3 : 0 < G → Vb.real p = true) : AV 0 G Va Vb := by
  intro u L hu hLn hLa hLb
  let ra : Pos → Int := fun q => if Va.real q then 1 else 0
  let rb : Pos → Int := fun q => if Vb.real q then 1 else 0
  have hle : ∀ q ∈ L, rb q ≤ ra q := by
    intro q _
    by_cases h : Vb.real q = true
    · simp [rb, ra, h, h1 q h]
    · have : rb q = 0 := by simp [rb, h]
      by_cases h' : Va.real q = true <;> simp [this, ra, h']
  have hcnt_a : (cnt L Va : Int) = sumL L ra := cnt_eq L Va
  have hcnt_b : (cnt L Vb : Int) = sumL L rb := cnt_eq L Vb
  have hs := sumL_le hle
  refine ⟨by omega, fun he => ?_⟩
  have heq : ∀ q ∈ L, rb q = ra q := sumL_eq_of_le hle (by omega)
  have hpb : ∀ q, (if Vb.real q then dot u q else 0) = rb q * dot u q := by
    intro q; by_cases h : Vb.real q = true <;> simp [rb, h]
  have hpa : ∀ q, (if Va.real q then dot u q else 0) = ra q * dot u q := by
    intro q; by_cases h : Va.real q = true <;> simp [ra, h]
  have hphi : phi L u Vb = phi L u Va := by
    rw [phi_eq, phi_eq, sumL_congr (fun q _ => hpb q), sumL_congr (fun q _ => hpa q)]
    exact sumL_congr (fun q hq => by rw [heq q hq])
  refine ⟨by omega, ?_⟩
  let wa : Pos → Int := fun q => (Va.w q : Int)
  let wb : Pos → Int := fun q => (Vb.w q : Int)
  have hpt : ∀ q ∈ L, ra q * wa q + (if q = p then (G : Int) else 0) ≤ rb q * wb q := by
    intro q hq
    by_cases h : Vb.real q = true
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
    exact hLb p (real_ne_air _ _ (h3 hG))
  have hsum := sumL_le hpt
  have hG : sumL L (fun q => if q = p then (G : Int) else 0) = if 0 < G then (G : Int) else 0 := by
    by_cases hG : 0 < G
    · rw [sumL_single L hLn p (hpL hG) (fun _ => (G : Int))]; simp [hG]
    · have : G = 0 := by omega
      subst this; simp [sumL_zero]
  rw [sumL_add, hG] at hsum
  have hpot_a : (pot L Va : Int) = sumL L (fun q => ra q * wa q) := by
    rw [pot_eq]; apply sumL_congr; intro q _; by_cases h : Va.real q = true <;> simp [ra, wa, h]
  have hpot_b : (pot L Vb : Int) = sumL L (fun q => rb q * wb q) := by
    rw [pot_eq]; apply sumL_congr; intro q _; by_cases h : Vb.real q = true <;> simp [rb, wb, h]
  by_cases hG0 : 0 < G
  · simp [hG0] at hsum; omega
  · have : G = 0 := by omega
    subst this; simp at hsum; omega

/-- a real cell disappears and no real cell appears: the count drops. -/
theorem AV_loss (Va Vb : View) (p : Pos) (S G : Nat)
    (h1 : ∀ q, Vb.real q = true → Va.real q = true)
    (hp : Va.real p = true) (hp' : Vb.real p = false) : AV S G Va Vb := by
  intro u L hu hLn hLa hLb
  let ra : Pos → Int := fun q => if Va.real q then 1 else 0
  let rb : Pos → Int := fun q => if Vb.real q then 1 else 0
  have hle : ∀ q ∈ L, rb q ≤ ra q := by
    intro q _
    by_cases h : Vb.real q = true
    · simp [rb, ra, h, h1 q h]
    · have : rb q = 0 := by simp [rb, h]
      by_cases h' : Va.real q = true <;> simp [this, ra, h']
  have hcnt_a : (cnt L Va : Int) = sumL L ra := cnt_eq L Va
  have hcnt_b : (cnt L Vb : Int) = sumL L rb := cnt_eq L Vb
  have hs := sumL_le hle
  have hpL : p ∈ L := hLa p (real_ne_air _ _ hp)
  have hlt : ∃ q ∈ L, rb q < ra q := ⟨p, hpL, by simp [rb, ra, hp, hp']⟩
  have : sumL L rb < sumL L ra := by
    by_cases h : sumL L rb < sumL L ra
    · exact h
    · exfalso
      have := sumL_eq_of_le hle (by omega) p hpL
      simp [rb, ra, hp, hp'] at this
  refine ⟨by omega, fun he => by omega⟩

/-- `z` contributes no weight to a piston looking at it. -/
def NC (V : View) (z : Pos) : Prop := ∀ s f, V.world z = .moving s f → V.real z = false

/-- cell-wise facts for a cell `q` that is only quietly changed (CR, same BE), where the cells it looks at
    are either quietly changed or contribute no weight before. -/
theorem cr_cell2 {Va Vb : View} (q : Pos) (hc : CR (Va.world q) (Vb.world q)) (hbq : Va.be q = Vb.be q)
    (hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NC Va z) :
    (Vb.real q = true → Va.real q = true) ∧ (Vb.real q = true → Va.w q ≤ Vb.w q) := by
  by_cases hm : ∃ s f, Vb.world q = .moving s f
  · obtain ⟨s, f, hy⟩ := hm
    have hx : Va.world q = .moving s f := by
      have := CR_moving hc (by rw [hy]; rfl); rw [hy] at this; exact this
    have e1 : Va.real q = Vb.real q := by simp [View.real, hx, hy, hbq]
    have e2 : Va.w q = Vb.w q := by simp [View.w, hx, hy, hbq]
    exact ⟨fun h => e1 ▸ h, fun _ => e2 ▸ Nat.le_refl _⟩
  · have hnm : ∀ s f, Vb.world q ≠ .moving s f := fun s f h => hm ⟨s, f, h⟩
    have hrb : Vb.real q = realBS (Vb.world q) := real_of_nonmoving _ _ hnm
    have hxy : Va.world q = Vb.world q ∨
        ((Va.world q).btype = (Vb.world q).btype ∧
          ((Va.world q).btype = .observer ∨ (Va.world q).btype = .lamp ∨ (Va.world q).btype = .noteBlock)) ∨
        (RA (Va.world q) ∧ Vb.world q = .air) := hc
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rw [hrb] at hr
      rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
      · rw [real_of_nonmoving _ _ (by rw [h]; exact hnm), h]; exact hr
      · obtain ⟨n1, n2, n3⟩ := cls_not_moving c
        rw [real_of_nonmoving _ _ n1]; exact n3
      · rw [h] at hr; simp [realBS] at hr
    · rw [hrb] at hr
      by_cases he : ∃ s f, Vb.world q = .piston s f true
      · obtain ⟨s, f, hy⟩ := he
        have hx : Va.world q = Vb.world q := by
          rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
          · exact h
          · exfalso; rw [hy] at e; rcases c with c | c | c <;> rw [c] at e <;> cases s <;> simp [BS.btype] at e
          · rw [hy] at h; cases h
        rw [hy] at hx
        rcases hz (q.rel f 2) with ⟨hz1, hz2⟩ | hnc
        · by_cases hzm : ∃ s' f', Vb.world (q.rel f 2) = .moving s' f'
          · obtain ⟨s', f', hzy⟩ := hzm
            have hzx : Va.world (q.rel f 2) = Vb.world (q.rel f 2) := CR_moving hz1 (by rw [hzy]; rfl)
            have : Va.w q = Vb.w q := by
              simp only [View.w, hx, hy]
              rw [hzx, hz2]
            exact this ▸ Nat.le_refl _
          · have hzn : ∀ s' f', Va.world (q.rel f 2) ≠ .moving s' f' := by
              intro s' f' h
              have := CR_hasBE hz1 (by rw [h]; rfl)
              rw [h] at this
              exact hzm ⟨s', f', this⟩
            have h0 : Va.w q = 0 := by
              simp only [View.w, hx]
              cases hh : Va.world (q.rel f 2) with
              | moving s' f' => exact absurd hh (hzn s' f')
              | _ => simp
            omega
        · have h0 : Va.w q = 0 := by
            simp only [View.w, hx]
            cases hh : Va.world (q.rel f 2) with
            | moving s' f' =>
              have := hnc s' f' hh
              unfold View.real at this
              rw [hh] at this
              cases hb : Va.be (q.rel f 2) with
              | none => simp
              | some b => simp [hb] at this; simp [this]
            | _ => simp
          omega
      · have h0 : Va.w q = 0 := by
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

/-- one cell `p` is edited, everything else is quiet; `p` was not weight-bearing before. -/
theorem AV_edit (Va Vb : View) (p : Pos) (G : Nat)
    (hcr : ∀ q, q ≠ p → CR (Va.world q) (Vb.world q) ∧ Va.be q = Vb.be q)
    (hp0 : NC Va p)
    (hp : Vb.real p = true → Va.real p = true ∧ Va.w p + G ≤ Vb.w p)
    (hG : 0 < G → Vb.real p = true) : AV 0 G Va Vb := by
  have hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NC Va z := by
    intro z
    by_cases h : z = p
    · subst h; exact Or.inr hp0
    · exact Or.inl (hcr z h)
  apply AV_pt Va Vb p G
  · intro q hq
    by_cases h : q = p
    · subst h; exact (hp hq).1
    · exact (cr_cell2 q (hcr q h).1 (hcr q h).2 hz).1 hq
  · intro q hq
    by_cases h : q = p
    · subst h; simp; exact (hp hq).2
    · simp only [h, ite_false, Nat.add_zero]
      exact (cr_cell2 q (hcr q h).1 (hcr q h).2 hz).2 hq
  · exact hG

end UM.Speed
