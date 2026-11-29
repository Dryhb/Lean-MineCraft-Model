/-
  UM.Speed.P2REv : rear-sum accounting of one block event (extension part).
-/
import UM.Speed.P2RGeo
import UM.Speed.P2RFresh

namespace UM.Speed
open UM

theorem cnt_mono {L : List Pos} {Va Vb : View} (h : ∀ q, Vb.real q = true → Va.real q = true) :
    cnt L Vb ≤ cnt L Va :=
  (filter_sub_of_imp L (Vb.real) (Va.real) (fun x _ hx => h x hx)).length_le

theorem cnt_congr {L : List Pos} {Va Vb : View} (h : ∀ q, Va.real q = Vb.real q) : cnt L Va = cnt L Vb := by
  have : Va.real = Vb.real := funext h
  unfold cnt; rw [this]

/-- a cell is in the cover when it is non-air in the end state of a covered run. -/
theorem cov_end {L : List Pos} {a b : St} (hc : Cov L a b) {q : Pos} (h : b.world q ≠ .air) (hF : Frame a b) :
    q ∈ L := by
  by_cases he : b.world q = a.world q
  · exact hc.2.1 q (by rw [← he]; exact h)
  · exact hc.2.2 q (hF.2.1 q he)

theorem cntK_all (L : List Pos) (V : View) : cntK allT L V = cnt L V := by
  unfold cntK cnt
  have : V.realK allT = V.real := funext fun p => by simp [View.realK, allT]
  rw [this]

theorem slimeFree_of_S {s : St} (h : SlimeFreeS s) : SlimeFree s := by
  intro q
  have hq := h q
  by_cases hm : (s.world q).isMoving = true
  · cases hw : s.world q <;> simp_all [BS.isMoving]
  · have hnm : ∀ a b, s.view.world q ≠ .moving a b := by
      intro a b hab
      apply hm
      have : s.world q = .moving a b := hab
      rw [this]; rfl
    rw [blk_nm s.view q hnm] at hq
    exact hq

theorem extRear (hQ : QsSetBlock) (hM : MbSplit) (d : Dir) :
    ∀ n sticky dir e p b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = true → SlimeFreeS s →
    ∀ E, E = (pistonEv n sticky dir p 0 b1 |>.run s).2 → E.oos = none →
    ∀ L, Cov L s E → cnt L E.view = cnt L s.view →
      (Fresh s dir E → dir.axis = d.axis) →
      rearSum L E.view d ≤ rearSum L s.view d := by
  intro n sticky dir e p b1 s hst hinv hh hoos hsig hsf E hE hres L hcov hcnt hax
  have hLs : LiveMv s := liveMv_of_inv hinv
  have hBe : BeOK s := ⟨hinv.mapSize, fun p id h hr => (hinv.mapLive p id h hr).1⟩
  have hpa : s.world p ≠ .air := by rw [hst]; intro h; cases h
  rw [run_pistonEv_ext n sticky dir p b1 s hsig] at hE
  have hFin : Frame ((moveBlocks n p dir sticky true).run s).2 E := by
    rw [hE]
    split
    · exact frame_sb n _ _ _ _ _ _
    · exact frame_refl _
  have hFm := frame_mb n p dir sticky true s
  have hFE : Frame s E := frame_trans hFm hFin
  have hoosM : ((moveBlocks n p dir sticky true).run s).2.oos = none := oos_back hFin hres
  cases n with
  | zero =>
    exfalso
    have := Ret.moveBlocks_zero p dir sticky true s
    rw [hoosM] at this; simp at this
  | succ m =>
    rcases hM m p dir sticky true s hLs with h | ⟨hb, hq⟩ | ⟨hb, t1, r, hq1, hext, hl1, hres1, hmc, hq2⟩
    · rw [hoosM] at h; simp at h
    · rw [if_neg (by simp [hb])] at hE
      have hEM : E = ((moveBlocks (m+1) p dir sticky true).run s).2 := hE
      have hr : ∀ q, E.view.real q = true → s.view.real q = true := fun q h => hq.real (by rw [← hEM]; exact h)
      have := (Rear.loss_quiet hr hcnt d).2.1
      omega
    · rw [if_pos hb] at hE
      have ht1 : t1 = s := hext rfl
      rw [ht1] at hres1 hmc hq2
      have hdef : ∀ x : St, ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run x).2 =
          ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run x).2 := fun _ => rfl
      rw [hdef] at hE
      obtain ⟨hAV0, hLI, -, hIw, hIbe, hsupp, -⟩ := mbCoreAVK' p dir sticky true r s hLs hBe hpa hres1 hmc
      obtain ⟨-, hnd, -, hP, -, hcl⟩ := resolve_facts s p dir true r hres1
      have hpT : p ∉ r.toPush := fun h => (hP p h).2 rfl
      have hAV := hAV0 allT rfl rfl
      have hmc' : ((mbCore p dir sticky true r).run s).1 = true := hmc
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
      · rw [hE] at hres; rw [hres] at h; simp at h
      · generalize hF : ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run Ms).2 = F at *
        subst hE
        have hIp : I.world p = BS.piston sticky dir e := by rw [hIw, hst]
        have hnm : ∀ s' f', I.view.world p ≠ .moving s' f' := by
          intro s' f' h; have : I.world p = _ := h; rw [hIp] at this; cases this
        -- real sets of I and of the written ideal agree
        have hrealW : ∀ q, (wr I p (BS.piston sticky dir true)).view.real q = I.view.real q := by
          intro q
          by_cases hqp : q = p
          · subst hqp
            have h1 : (wr I q (BS.piston sticky dir true)).view.real q = true :=
              pw_real_piston sticky dir true _ q (by simp [wr, updFun, St.view])
            have h2 : I.view.real q = true := pw_real_piston sticky dir e _ q (by simpa [St.view] using hIp)
            rw [h1, h2]
          · have hb : (wr I p (BS.piston sticky dir true)).beAt q = I.beAt q := rfl
            have hw : (wr I p (BS.piston sticky dir true)).world q = I.world q := by simp [wr, updFun, hqp]
            unfold View.real
            simp only [St.view, hb, hw]
        have hrealF : ∀ q, E.view.real q = true → I.view.real q = true := fun q h => by
          rw [← hrealW]; exact hq3.real h
        have hFall : Frame s E := frame_trans hFm hFin
        have hsuppL : ∀ q, I.view.world q ≠ .air → q ∈ L := by
          intro q hq
          rcases hsupp q hq with h | h
          · exact hcov.2.1 q h
          · have hqp : q ≠ p := by
              intro hqp; subst hqp
              have : (I.world q).isMoving = true := h
              rw [hIp] at this; simp [BS.isMoving] at this
            have h1 : (wr I p (BS.piston sticky dir true)).world q = I.world q := by
              simp [wr, updFun, hqp]
            have h2 := CR_isMoving (hq3.2.2 q)
            rw [h1] at h2
            have : (E.world q).isMoving = true := by rw [← h2]; exact h
            exact cov_end hcov (moving_ne_air this) hFall
        have hcI : cnt L I.view ≤ cnt L s.view := by
          have := (hAV ⟨0, 0, 0⟩ L ⟨by decide, by decide, by decide⟩ hcov.1 (fun q h => hcov.2.1 q h) hsuppL).1
          rwa [cntK_all, cntK_all] at this
        have hcF : cnt L E.view ≤ cnt L I.view := cnt_mono hrealF
        have hcIe : cnt L I.view = cnt L s.view := by omega
        have hFI : ∀ q ∈ L, I.view.real q = E.view.real q := Rear.real_eq_of_cnt hrealF (by omega)
        have hrF : rearSum L E.view d = rearSum L I.view d := (Rear.rear_congr L I.view E.view d hFI).1.symm
        rw [hrF]
        by_cases hT0 : r.toPush = []
        · have hIs := shadow_ext_real0 hT0 hBe hI hmc'
          have := (Rear.loss_quiet hIs hcIe d).2.1
          omega
        · have hsf' := slimeFree_of_S hsf
          obtain ⟨k, hk12, hk⟩ := pushRayP s p dir r hsf' hres1
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with h0 | h0
            · subst h0; exact absurd (by simpa using hk) hT0
            · exact h0
          have hP' : ∀ q ∈ r.toPush, Pushed (s.get q) = true := fun q hq => (hP q hq).1
          have hI' := shadow_ext_real hk1 hk hnd hpT hP' hBe hI hmc'
          have hmem : ∀ x, x ∈ r.toPush ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ x = p.rel dir i := by
            intro x; rw [hk]; exact mem_ray
          have hpR : s.view.real p = true := pw_real_piston sticky dir e _ p (by simpa [St.view] using hst)
          have hTr : ∀ i : Int, 1 ≤ i → i ≤ k → s.view.real (p.rel dir i) = true := by
            intro i h1 h2
            exact real_pushed s _ (by simpa [St.get] using hP' _ ((hmem _).2 ⟨i, h1, h2, rfl⟩))
          have hend : s.view.real (p.rel dir ((k : Int) + 1)) = false := by
            have hxk : p.rel dir (k : Int) ∈ r.toPush := (hmem _).2 ⟨k, by omega, by omega, rfl⟩
            have hcl' := hcl _ hxk
            simp only [↓reduceIte] at hcl'
            rcases hcl' with h | h
            · exfalso
              rw [rel_step] at h
              obtain ⟨i, h1, h2, h3⟩ := (hmem _).1 h
              have := rel_injP p dir _ _ h3
              omega
            · rw [rel_step] at h
              have h' : s.world (p.rel dir ((k : Int) + 1)) = .air := by simpa [St.get] using h
              rw [real_of_nonmoving s.view _ (by intro a b hab; have : s.world (p.rel dir ((k : Int) + 1)) = _ := hab; rw [h'] at this; cases this)]
              show realBS (s.world _) = false
              rw [h']; rfl
          have hca : ∀ q, s.view.real q = true → q ∈ L := by
            intro q hq
            apply hcov.2.1
            intro hair
            have : s.view.real q = false := by
              rw [real_of_nonmoving s.view q (by intro a b hab; have : s.world q = _ := hab; rw [hair] at this; cases this)]
              show realBS (s.world q) = false
              rw [hair]; rfl
            rw [this] at hq; cases hq
          have hcb : ∀ q, I.view.real q = true → q ∈ L := by
            intro q hq
            apply hsuppL
            intro hair
            have : I.view.real q = false := by
              rw [real_of_nonmoving I.view q (by intro a b hab; have : I.view.world q = _ := hab; rw [hair] at this; cases this)]
              show realBS (I.view.world q) = false
              rw [hair]; rfl
            rw [this] at hq; cases hq
          have hdest : I.view.real (p.rel dir ((k : Int) + 1)) = true :=
            (hI' _).2 (Or.inr ⟨k, by omega, by omega, rfl⟩)
          have hqL := hcb _ hdest
          have hFq : E.view.real (p.rel dir ((k : Int) + 1)) = true := by
            rw [← hFI _ hqL]; exact hdest
          have he : dir.axis = d.axis := hax (by
            have hfr := (mbCore_fresh p dir sticky true r s hT0).2
            rw [hI] at hfr; exact hfr.of_bes hq3.1)
          exact (Rear.ray_push hcov.1 d dir he hca hcb k hk1 hpR hTr hend hI').2

end UM.Speed
