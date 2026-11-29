import UM.Speed.P3
import UM.Speed.InvHasEng
import UM.Speed.Reduce
import UM.Speed.Final
import UM.Speed.InvLowEng
namespace UM.Speed
open UM

theorem CR_bt {x y : BS} (h : CR x y) (hr : realBS y = true) : x.btype = y.btype := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, rfl⟩
  · rfl
  · exact e
  · simp [realBS] at hr

theorem blk_nm' (V : View) (p : Pos) (hm : (V.world p).isMoving = false) : V.blk p = V.world p := by
  unfold View.blk
  cases hw : V.world p <;> simp_all [BS.isMoving]

theorem blk_m (s : St) (p : Pos) (hm : (s.world p).isMoving = true) :
    s.view.blk p = match s.beAt p with | some e => e.moved | none => BS.air := by
  unfold View.blk
  cases hw : s.world p <;> simp_all [BS.isMoving, St.view]
  cases s.beAt p <;> simp [BE.v]

theorem realK_of' {k : BType → Bool} {V : View} {p : Pos} (h1 : V.real p = true) (h2 : k (V.blk p).btype = true) :
    V.realK k p = true := by simp [View.realK, h1, h2]

theorem realK_split {k : BType → Bool} {V : View} {p : Pos} (h : V.realK k p = true) :
    V.real p = true ∧ k (V.blk p).btype = true := by
  simpa [View.realK] using h

/-- acct_of_pw for a class -/
theorem acctK_of_pw {a b : St} (k : BType → Bool) (K : Nat)
    (hr : ∀ p, b.view.realK k p = true → a.view.realK k p = true)
    (hw : ∀ p, b.view.realK k p = true → a.view.w p ≤ b.view.w p + K) : AcctK k 0 0 K a b := by
  intro u L _ _
  have hsub := filter_sub_of_imp L (b.view.realK k) (a.view.realK k) (fun x _ hx => hr x hx)
  have hle : cntK k L b.view ≤ cntK k L a.view := hsub.length_le
  refine ⟨hle, fun heq => ?_⟩
  have hl : (L.filter (b.view.realK k)) = (L.filter (a.view.realK k)) := hsub.eq_of_length heq
  have hmem : ∀ x ∈ L.filter (b.view.realK k), b.view.realK k x = true := fun x hx => (List.mem_filter.1 hx).2
  refine ⟨?_, ?_⟩
  · have : phiK k L u b.view = phiK k L u a.view := by unfold phiK; rw [hl]
    omega
  · have h1 : potK k L a.view = ((L.filter (b.view.realK k)).map a.view.w).sum := by unfold potK; rw [hl]
    have h2 := sum_map_le (L.filter (b.view.realK k)) a.view.w b.view.w K (fun x hx => hw x (hmem x hx))
    have h3 : cntK k L b.view = (L.filter (b.view.realK k)).length := rfl
    have h4 : cntK k L a.view = cntK k L b.view := heq.symm
    have h5 : potK k L b.view = ((L.filter (b.view.realK k)).map b.view.w).sum := rfl
    rw [h1, h5, h4, h3]; omega

theorem Qs.blk {a b : St} (h : Qs a b) {p : Pos} (hr : b.view.real p = true) :
    (a.view.blk p).btype = (b.view.blk p).btype := by
  have hmv := CR_isMoving (h.2.2 p)
  by_cases hm : (b.world p).isMoving = true
  · have := Qs.moving h hm
    have hma : (a.world p).isMoving = true := by rw [this]; exact hm
    rw [blk_m a p hma, blk_m b p hm, h.2.1 p]
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    have hm2 : (a.world p).isMoving = false := by rw [hmv]; exact hm'
    rw [blk_nm' _ _ hm2, blk_nm' _ _ hm']
    rw [real_nm _ _ hm'] at hr
    exact CR_bt (h.2.2 p) hr

theorem Qs.acctK {a b : St} (h : Qs a b) (k : BType → Bool) : AcctK k 0 0 0 a b :=
  acctK_of_pw k 0 (fun p hr => by
      obtain ⟨h1, h2⟩ := realK_split hr
      exact realK_of' (h.real h1) (by rw [h.blk h1]; exact h2))
    (fun p hr => by rw [h.w (realK_split hr).1]; omega)

theorem p1K : P1K := by
  intro n s _ _ _ _ _ k
  exact (blockTicksPhase_sq n s trivial).acctK k

end UM.Speed

namespace UM.Speed.X
open UM UM.Speed

theorem Ph.blk {a b : St} (h : Ph a b) {p : Pos} (hr : b.view.real p = true) :
    (a.view.blk p).btype = (b.view.blk p).btype := by
  by_cases hm : (b.world p).isMoving = true
  · have ha : (a.world p).isMoving = true := by rw [h.c1 p hm]; exact hm
    rw [real_m b p hm] at hr
    rw [blk_m a p ha, blk_m b p hm]
    cases hb : b.beAt p with
    | none => rw [hb] at hr; simp at hr
    | some e' =>
      obtain ⟨e, he, f1, -⟩ := h.beB1 hb
      rw [he]; simp only []; rw [f1]
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    rw [real_nm _ _ hm'] at hr
    rw [blk_nm' b.view p hm']
    by_cases ha : (a.world p).isMoving = true
    · rcases h.c3 p ha with e | ⟨id, h1, h2, h3, h4, h5⟩
      · exfalso; rw [e] at hm'; rw [ha] at hm'; cases hm'
      · have hae : a.beAt p = some (a.bes[id]!) := by
          unfold St.beAt; rw [h1]; simp [h2]
        rw [blk_m a p ha, hae]; exact CR_bt h4 hr
    · have ha' : (a.world p).isMoving = false := by simpa using ha
      rw [blk_nm' a.view p ha']
      exact CR_bt (h.c2 p ha') hr

theorem Ph.acctK {a b : St} (h : Ph a b) (k : BType → Bool) : AcctK k 0 0 1 a b :=
  acctK_of_pw k 1 (fun p hr => by
      obtain ⟨h1, h2⟩ := realK_split hr
      exact realK_of' (h.real h1) (by rw [h.blk h1]; exact h2))
    (fun p hr => h.w (realK_split hr).1)

theorem p3SpecK_mv (n : Nat) (s : St) (hI : Inv s) (hM : MvOK s) (hh : s.handling = false)
    (hs : s.oos = none) (hoos : (ph3 n s).oos = none) (hnz : NZ s (ph3 n s)) (k : BType → Bool) :
    AcctK k 0 0 1 s (ph3 n s) := by
  obtain ⟨hup, hnt, hnp, hms, hml, hlm, hto, -⟩ := hI
  let a : St := { s with tickingBE := true, tickers := s.tickers ++ s.pendingT, pendingT := [] }
  have hl : a.tickers = s.tickers := by
    show s.tickers ++ s.pendingT = s.tickers
    rw [hnp]; simp
  have AI : AInv a a.tickers := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hl]; exact hto.1
    · intro w₁ h1 w₂ h2 id e1 e2 e3
      rw [hl] at h1 h2
      exact hto.2 w₁ h1 w₂ h2 id e1 e2 e3
    · intro id hid hr hl'
      exact hlm id hid hr hl'
  have MV : MvOK a := hM
  have hsum : ((ph3 n s)) = ((tickBlockEntities n).run s).2 := rfl
  have hrun : ((tickBlockEntities n).run s).2 =
      { ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } := rfl
  rw [hsum, hrun] at hoos ⊢
  rcases loop_ph n a a.tickers AI MV a.tickers [] [] a rfl (Ph.refl a) (fun _ _ => rfl) with hP | hos
  · have hP' := hP.congr (c := { ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false }) rfl rfl rfl rfl
    exact hP'.acctK k
  · exfalso
    have : ({ ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } : St).oos.isSome = true := hos
    rw [hoos] at this; cases this

end UM.Speed.X

namespace UM.Speed
theorem p3K : P3K := by
  intro n s hI hh hs hoos hnz k
  exact X.p3SpecK_mv n s hI.toInv hI.toInv.movedOK hh hs hoos hnz k
end UM.Speed

namespace UM.Speed
open UM
/-! ## Class-restricted accounting: composition -/

theorem AcctK.cast {k : BType → Bool} {S P K S' P' K' : Nat} {a b : St} (hS : S = S') (hP : P = P') (hK : K = K')
    (h : AcctK k S P K a b) : AcctK k S' P' K' a b := by subst hS hP hK; exact h

theorem AcctK.comp {k : BType → Bool} {S1 P1 K1 S2 P2 K2 : Nat} {a m b : St} (h1 : AcctK k S1 P1 K1 a m)
    (h2 : AcctK k S2 P2 K2 m b) (f1 : Frame a m) (e2 : Ext m b) :
    AcctK k (S1 + S2) (P1 + P2) (K1 + K2) a b := by
  intro u L hu c
  obtain ⟨hc1, hq1⟩ := h1 u L hu (cov_left e2 c)
  obtain ⟨hc2, hq2⟩ := h2 u L hu (cov_right f1 e2 c)
  refine ⟨by omega, fun heq => ?_⟩
  have e1 : cntK k L m.view = cntK k L a.view := by omega
  have e3 : cntK k L b.view = cntK k L m.view := by omega
  obtain ⟨p1, q1⟩ := hq1 e1
  obtain ⟨p2, q2⟩ := hq2 e3
  rw [e1] at q2
  refine ⟨by omega, ?_⟩
  rw [Nat.add_mul]
  omega

theorem acctK_view {k : BType → Bool} {a b : St} (h : a.view = b.view) : AcctK k 0 0 0 a b := by
  intro u L hu c
  rw [← h]
  refine ⟨Nat.le_refl _, fun _ => ⟨Int.le_add_of_nonneg_right (by decide), by simp⟩⟩

/-! ## sumK -/

theorem sumK_append (k : BType → Bool) (M1 M2 : List (List BS)) : sumK k (M1 ++ M2) = sumK k M1 + sumK k M2 := by
  unfold sumK; rw [List.map_append, List.sum_append]

theorem movesOK_append {M1 M2 : List (List BS)} (h1 : MovesOK M1) (h2 : MovesOK M2) : MovesOK (M1 ++ M2) := by
  intro m hm
  rcases List.mem_append.1 hm with h | h
  · exact h1 m h
  · exact h2 m h

theorem sumK_all_le (M : List (List BS)) (h : MovesOK M) : sumK allT M ≤ 12 * M.length := by
  induction M with
  | nil => simp [sumK]
  | cons m M ih =>
    have h1 : MovesOK M := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := (h m (List.mem_cons_self ..)).2
    have := ih h1
    have e : sumK allT (m :: M) = (m.filter (fun x => allT x.btype)).length + sumK allT M := by
      simp [sumK]
    have e2 : (m.filter (fun x => allT x.btype)).length ≤ m.length := List.length_filter_le _ _
    rw [e, List.length_cons]; omega

/-! ## Independence of the cover, shift invariance (class versions) -/

theorem filt_permK (k : BType → Bool) (V : View) {L1 L2 : List Pos} (n1 : L1.Nodup) (n2 : L2.Nodup)
    (c1 : ∀ p, V.realK k p = true → p ∈ L1) (c2 : ∀ p, V.realK k p = true → p ∈ L2) :
    (L1.filter (V.realK k)).Perm (L2.filter (V.realK k)) := by
  refine (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist n1)
    (List.Nodup.sublist List.filter_sublist n2)).2 (fun a => ?_)
  simp only [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact ⟨c2 a h, h⟩
  · rintro ⟨_, h⟩; exact ⟨c1 a h, h⟩

theorem indepK (k : BType → Bool) (V : View) (u : Vec) {L1 L2 : List Pos} (n1 : L1.Nodup) (n2 : L2.Nodup)
    (c1 : ∀ p, V.realK k p = true → p ∈ L1) (c2 : ∀ p, V.realK k p = true → p ∈ L2) :
    cntK k L1 V = cntK k L2 V ∧ phiK k L1 u V = phiK k L2 u V ∧ potK k L1 V = potK k L2 V := by
  have h := filt_permK k V n1 n2 c1 c2
  refine ⟨h.length_eq, perm_sum_int (h.map _), (h.map V.w).sum_nat⟩

theorem realK_shift (k : BType → Bool) {v : Vec} {V' V : View} (h : ShV v V' V) (p : Pos) :
    V'.realK k p = V.realK (k) (p.unshift v) := by
  have hb : V'.blk p = V.blk (p.unshift v) := by simp only [View.blk, h.1 p, h.2 p]
  simp only [View.realK, real_shift h p, hb]

theorem shift_statsK (k : BType → Bool) {v : Vec} {V' V : View} (h : ShV v V' V) (u : Vec) {L : List Pos}
    (hn : L.Nodup) (c : ∀ p, V.realK k p = true → p ∈ L) (c' : ∀ p, V'.realK k p = true → p ∈ L) :
    cntK k L V' = cntK k L V ∧ phiK k L u V' = phiK k L u V + (cntK k L V : Int) * dv u v ∧
      potK k L V' = potK k L V := by
  have hn' : (L.map (Pos.unshift v)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab hh => hab (unshift_inj v hh)) hn
  have c2 : ∀ q, V.realK k q = true → q ∈ L.map (Pos.unshift v) := by
    intro q hq
    refine List.mem_map.2 ⟨q.shift v, c' _ ?_, unshift_shift v q⟩
    rw [realK_shift k h, unshift_shift]; exact hq
  have hmap : (L.filter (V'.realK k)).map (Pos.unshift v) = (L.map (Pos.unshift v)).filter (V.realK k) := by
    have : ((V.realK k) ∘ Pos.unshift v) = V'.realK k := funext fun p => (realK_shift k h p).symm
    rw [List.filter_map, this]
  obtain ⟨i1, i2, i3⟩ := indepK k V u hn hn' c c2
  have hlen : (L.filter (V'.realK k)).length = cntK k (L.map (Pos.unshift v)) V := by
    unfold cntK; rw [← hmap, List.length_map]
  have hcnt : cntK k L V' = cntK k L V := by
    unfold cntK at hlen i1 ⊢
    rw [hlen, ← i1]
  refine ⟨hcnt, ?_, ?_⟩
  · unfold phiK at *
    rw [sum_dot u v (L.filter (V'.realK k)), hmap, i2]
    have : (L.filter (V'.realK k)).length = cntK k L V := hcnt
    rw [this]
  · unfold potK at *
    rw [i3, ← hmap, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    exact w_shift h p

/-! ## The per-class bound -/

theorem bound_k (k : BType → Bool) {S P K : Nat} {s s' : St} {v : Vec} {L : List Pos}
    (A : AcctK k S P K s s') (f : Frame s s') (hc : Cov L s s') (hobs : Obs.Eq s'.obs (s.obs.shift v)) :
    cntK k L s.view * v.norm1 ≤ S ∧ 3 * (S + P) ≤ K * cntK k L s.view := by
  have hsh := shv_of_obs hobs
  let u : Vec := ⟨sgn v.x, sgn v.y, sgn v.z⟩
  have hu : u.unit := ⟨sgn_le _, sgn_le _, sgn_le _⟩
  obtain ⟨_, hq⟩ := A u L hu hc
  have cr : ∀ p, s.view.realK k p = true → p ∈ L := fun p hp =>
    hc.2.1 p (real_nonair _ _ (realK_split hp).1)
  have cr' : ∀ p, s'.view.realK k p = true → p ∈ L := fun p hp =>
    cov_succ f hc p (real_nonair _ _ (realK_split hp).1)
  obtain ⟨e1, e2, e3⟩ := shift_statsK k hsh u hc.1 cr cr'
  obtain ⟨q1, q2⟩ := hq e1
  have hdv : dv u v = (v.norm1 : Int) := dv_sign v
  rw [e2, hdv] at q1
  rw [e3] at q2
  refine ⟨?_, by omega⟩
  have : ((cntK k L s.view * v.norm1 : Nat) : Int) ≤ (S : Int) := by
    push_cast; omega
  exact_mod_cast this


def DensityBound3' : Prop :=
  ∀ s T v, ValidFMI Inv3' s T v → ∀ L : List Pos, L.Nodup → (∀ p, s.world p ≠ .air → p ∈ L) →
    v.norm1 * (cntK allT L s.view + 12 * cntK pistonT L s.view) ≤ 4 * cntK pistonT L s.view * T

theorem invSpecI3' (hL : LowPhases) (hH : HasLvPhases) : InvSpecI Inv3' :=
  ⟨fun n s h hh ho => ⟨(invSpecJM_of mvPhases).1 n s h.1 hh ho, hL.1 n s h.2.1 ho, hH.1 n s h.2.2 ho⟩,
   fun n s h hh ho => ⟨(invSpecJM_of mvPhases).2.1 n s h.1 hh ho, hL.2.1 n s h.2.1 ho, hH.2.1 n s h.2.2 ho⟩,
   fun n s h hh ho => ⟨(invSpecJM_of mvPhases).2.2 n s h.1 hh ho, hL.2.2 n s h.2.1 ho, hH.2.2 n s h.2.2 ho⟩⟩

theorem tick_coreK3' (hF : FrameSpec) (hI : InvSpecI Inv3') (hH : HandSpec) (h1 : P1K) (h2 : P2K3') (h3 : P3K)
    {n : Nat} {s a0 a1 a2 a3 a4 : St} (ha0 : a0 = pre s) (ha1 : a1 = ph1 n a0)
    (ha2 : a2 = ph2 n a1) (ha3 : a3 = mid a2) (ha4 : a4 = ph3 n a3) (hinv : Inv3' s)
    (hso : s.oos = none) (hso' : a4.oos = none) (hnz : zeroTicks a4 = zeroTicks s) :
    ∃ M, MovesOK M ∧ (∀ k, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length 1 s a4) ∧
      Inv3' a4 ∧ a4.handling = false ∧ Frame s a4 := by
  have hpre : ∀ s, Inv3' s → Inv3' (pre s) := fun _ h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h.2⟩
  have hmid : ∀ s, Inv3' s → Inv3' (mid s) := fun _ h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h.2⟩
  have f0 : Frame s a0 := by rw [ha0]; exact frame_pre s
  have f1 : Frame a0 a1 := by rw [ha1]; exact hF.1 n a0
  have f2 : Frame a1 a2 := by rw [ha2]; exact hF.2.1 n a1
  have f3 : Frame a2 a3 := by rw [ha3]; exact frame_mid a2
  have f4 : Frame a3 a4 := by rw [ha4]; exact hF.2.2 n a3
  have o4 : a3.oos = none := oos_back f4 hso'
  have o3 : a2.oos = none := oos_back f3 o4
  have o2 : a1.oos = none := oos_back f2 o3
  have o1 : a0.oos = none := oos_back f1 o2
  have z0 : zeroTicks s ≤ zeroTicks a0 := zt_mono f0.1
  have z1 := zt_mono f1.1
  have z2 := zt_mono f2.1
  have z3 := zt_mono f3.1
  have z4 := zt_mono f4.1
  have hl0 : a0.handling = true := by rw [ha0]; rfl
  have hl3 : a3.handling = false := by rw [ha3]; rfl
  have hi0 : Inv3' a0 := by rw [ha0]; exact hpre _ hinv
  have hl1 : a1.handling = true := by
    have := hH.1 n a0; rw [← ha1] at this; rw [this]; exact hl0
  have hi1 : Inv3' a1 := by
    rw [ha1]; exact hI.1 n a0 hi0 hl0 (by rw [← ha1]; exact o2)
  have hi2 : Inv3' a2 := by
    rw [ha2]; exact hI.2.1 n a1 hi1 hl1 (by rw [← ha2]; exact o3)
  have hi3 : Inv3' a3 := by rw [ha3]; exact hmid _ hi2
  have hi4 : Inv3' a4 := by
    rw [ha4]; exact hI.2.2 n a3 hi3 hl3 (by rw [← ha4]; exact hso')
  have hl4 : a4.handling = false := by
    have := hH.2 n a3; rw [← ha4] at this; rw [this]; exact hl3
  have nz1 : NZ a0 a1 := by unfold NZ at *; omega
  have nz2 : NZ a1 a2 := by unfold NZ at *; omega
  have nz3 : NZ a3 a4 := by unfold NZ at *; omega
  obtain ⟨M, hM, A2⟩ := h2 n a1 hi1 hl1 o2 (by rw [← ha2]; exact o3) (by rw [← ha2]; exact nz2)
  refine ⟨M, hM, fun k hp hs => ?_, hi4, hl4, ?_⟩
  · have A0 : AcctK k 0 0 0 s a0 := acctK_view (by rw [ha0]; rfl)
    have A1 : AcctK k 0 0 0 a0 a1 := by
      have := h1 n a0 hi0.1 hl0 (by rw [ha0]; exact hso) (by rw [← ha1]; exact o2) (by rw [← ha1]; exact nz1) k
      rw [← ha1] at this; exact this
    have A3 : AcctK k 0 0 0 a2 a3 := acctK_view (by rw [ha3]; rfl)
    have A4 : AcctK k 0 0 1 a3 a4 := by
      have := h3 n a3 hi3.1 hl3 o4 (by rw [← ha4]; exact hso') (by rw [← ha4]; exact nz3) k
      rw [← ha4] at this; exact this
    have A2' : AcctK k (sumK k M) M.length 0 a1 a2 := by rw [ha2]; exact A2 k hp hs
    have B1 := A0.comp A1 f0 f1.1
    have B2 := B1.comp A2' (frame_trans f0 f1) f2.1
    have B3 := B2.comp A3 (frame_trans (frame_trans f0 f1) f2) f3.1
    have B4 := B3.comp A4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
    exact B4.cast (by omega) (by omega) (by omega)
  · exact frame_trans (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4

theorem tick_stepK3' (hF : FrameSpec) (hI : InvSpecI Inv3') (hH : HandSpec) (h1 : P1K) (h2 : P2K3') (h3 : P3K)
    {s s' : St} (hw : WFI Inv3' s) (hs : StepNZT s s') :
    ∃ M, MovesOK M ∧ (∀ k, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length 1 s s') ∧
      WFI Inv3' s' ∧ Frame s s' := by
  obtain ⟨⟨hso, n, hrun, hso'⟩, hnz⟩ := hs
  have hrun : s' = ph3 n (mid (ph2 n (ph1 n (pre s)))) := hrun.symm
  obtain ⟨M, hM, A, hi, hl, f⟩ := tick_coreK3' hF hI hH h1 h2 h3 (n := n) (s := s) (a0 := pre s)
    (a1 := ph1 n (pre s)) (a2 := ph2 n (ph1 n (pre s))) (a3 := mid (ph2 n (ph1 n (pre s))))
    (a4 := s') rfl rfl rfl rfl hrun hw.1 hso hso' hnz
  exact ⟨M, hM, A, ⟨hi, hl⟩, f⟩

theorem chainK3' (hF : FrameSpec) (hI : InvSpecI Inv3') (hH : HandSpec) (h1 : P1K) (h2 : P2K3') (h3 : P3K) :
    ∀ (T : Nat) {s s' : St}, WFI Inv3' s → ReachNZT T s s' →
    ∃ M, MovesOK M ∧ (∀ k, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length T s s') ∧
      Frame s s' := by
  intro T
  induction T with
  | zero =>
    intro s s' _ h
    have : s' = s := h
    subst this
    exact ⟨[], fun m hm => absurd hm (by simp), fun k _ _ => acctK_view rfl, frame_refl _⟩
  | succ k ih =>
    intro s s' hw ⟨m, hs, hr⟩
    obtain ⟨M1, hM1, A1, hwm, f1⟩ := tick_stepK3' hF hI hH h1 h2 h3 hw hs
    obtain ⟨M2, hM2, A2, f2⟩ := ih hwm hr
    refine ⟨M1 ++ M2, movesOK_append hM1 hM2, fun c hp hs' => ?_, frame_trans f1 f2⟩
    have := (A1 c hp hs').comp (A2 c hp hs') f1 f2.1
    rw [sumK_append, List.length_append]
    exact this.cast rfl rfl (Nat.add_comm _ _)

theorem densityFrom3' : LowPhases → HasLvPhases → P2K3' → DensityBound3' := by
  intro hLP hHP h2 s T v ⟨hw, hT, _, _, s', hr, hobs⟩ L hL hLc
  obtain ⟨M, hM, A, f⟩ := chainK3' frameSpec (invSpecI3' hLP hHP) handSpec p1K h2 p3K T hw hr
  obtain ⟨L0, hc⟩ := cover_exists f L hLc
  have Aa := A allT rfl rfl
  have Ap := A pistonT rfl rfl
  obtain ⟨a1, a2⟩ := bound_k allT Aa f hc hobs
  obtain ⟨b1, b2⟩ := bound_k pistonT Ap f hc hobs
  have hS := sumK_all_le M hM
  have cr : ∀ k, ∀ p, s.view.realK k p = true → p ∈ L := fun k p hp =>
    hLc p (real_nonair _ _ (realK_split hp).1)
  have cr0 : ∀ k, ∀ p, s.view.realK k p = true → p ∈ L0 := fun k p hp =>
    hc.2.1 p (real_nonair _ _ (realK_split hp).1)
  have i1 := (indepK allT s.view ⟨0,0,0⟩ hL hc.1 (cr allT) (cr0 allT)).1
  have i2 := (indepK pistonT s.view ⟨0,0,0⟩ hL hc.1 (cr pistonT) (cr0 pistonT)).1
  rw [← i1] at a1 a2
  rw [← i2] at b1 b2
  generalize cntK allT L s.view = C at *
  generalize cntK pistonT L s.view = n at *
  generalize sumK allT M = Sa at *
  generalize sumK pistonT M = Sp at *
  generalize M.length = P at *
  have e1 : v.norm1 * (C + 12 * n) = C * v.norm1 + 12 * (n * v.norm1) := by
    rw [Nat.mul_add, Nat.mul_comm v.norm1 C, Nat.mul_left_comm, Nat.mul_comm v.norm1 n]
  have e2 : 4 * n * T = 4 * (T * n) := by rw [Nat.mul_assoc, Nat.mul_comm n T]
  rw [e1, e2]
  omega



theorem densityBound3' : DensityBound3' := densityFrom3' lowPhases hasLvPhases (p2K3'_of lowEvent')

/-- plain worlds satisfy Inv3'. -/
theorem inv3'_of_ofList {s : St} (hb : s.bes = #[]) (hm : ∀ p, s.beMap p = none) (hw : s.wr = #[])
    (ht : ∀ p, s.tickerAt p = none) (htk : s.tickers = []) (hp : s.pendingT = [])
    (hu : s.upStack = [] ∧ s.upAdded = [] ∧ s.upCount = 0) (hk : s.tickingBE = false) : Inv3' s :=
  ⟨inv''_of_ofList hb hm hw ht htk hp hu hk,
   fun j hj => by rw [hb] at hj; simp at hj,
   fun p id h => by rw [hm] at h; cases h⟩

end UM.Speed
#print axioms UM.Speed.densityFrom3'
#print axioms UM.Speed.densityBound3'
#print axioms UM.Speed.inv3'_of_ofList
