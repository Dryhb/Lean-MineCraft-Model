/-
  NOTE: AVK_rel is deliberately absent: P2K is false under Inv'' (see report: vanishing real non-class cell
  removes a class-k piston's weight when a live BE has progressO = 2).
  UM.Speed.P2KCore : K-versions of the AV lemmas (view-level accounting for the real blocks of class k).
-/
import UM.Speed.P2KAcq
import UM.Speed.P2Shadow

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
