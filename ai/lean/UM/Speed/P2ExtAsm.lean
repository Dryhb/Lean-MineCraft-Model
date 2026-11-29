import UM.Speed.P2Split
import UM.Speed.P2Shadow

namespace UM.Speed
open UM

theorem liveMv_of_inv {s : St} (h : Inv s) : LiveMv s := by
  intro p hp
  unfold St.beAt at hp
  cases hm : s.beMap p with
  | none => simp [hm] at hp
  | some id =>
    simp only [hm] at hp
    by_cases hr : s.bes[id]!.removed = true
    · simp [hr] at hp
    · have hr' : s.bes[id]!.removed = false := by simpa using hr
      exact (h.mapLive p id hm hr').2.1

theorem run_pistonEv_ext (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) (t : St)
    (hs : t.pistonSignal p dir = true) :
    (pistonEv n sticky dir p 0 b1).run t =
      (if ((moveBlocks n p dir sticky true).run t).1 = true then
        ((setBlock n .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run
          ((moveBlocks n p dir sticky true).run t).2)
       else (false, ((moveBlocks n p dir sticky true).run t).2)) := by
  unfold pistonEv
  rw [getA']
  simp [hs, discard]
  rcases h : (moveBlocks n p dir sticky true).run t with ⟨b, t'⟩
  cases b <;> simp [h] <;> rfl

theorem frame_mb (n : Nat) (p : Pos) (dir : Dir) (sticky ext : Bool) (s : St) :
    Frame s ((moveBlocks n p dir sticky ext).run s).2 :=
  (engP frameTickOK.toPrimOK n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p dir sticky ext s

theorem frame_sb (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (s : St) :
    Frame s ((setBlock n site p st fl lim).run s).2 :=
  (engP frameTickOK.toPrimOK n).1 site p st fl lim s

theorem wr_self_view (I : St) (p : Pos) (st : BS) (h : I.world p = st) : (wr I p st).view = I.view := by
  have : (wr I p st).world = I.world := by
    funext q; simp only [wr, updFun]; split
    · rename_i hq; subst hq; exact h.symm
    · rfl
  simp only [St.view, St.beAt]
  rw [show (wr I p st).beMap = I.beMap from rfl, show (wr I p st).bes = I.bes from rfl, this]

theorem AV_of_Qs {a b : St} (h : Qs a b) : AV 0 0 a.view b.view := by
  have := AV_pt a.view b.view (Pos.mk 0 0 0) 0 (fun q hq => Qs.real h hq)
    (fun q hq => by simp [Qs.w h hq]) (fun h => absurd h (by omega))
  exact this

theorem moving_ne_air {x : BS} (h : x.isMoving = true) : x ≠ .air := by
  intro e; subst e; simp [BS.isMoving] at h

theorem extFrom : ExtFrom := by
  intro hQ hM hC hA n sticky dir e p b1 s hst hinv hh hoos hsig hres hz
  have hLs : LiveMv s := liveMv_of_inv hinv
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
      exact ⟨0, 0, by omega, acct_of_qs hq (by simpa using hFm)⟩
    · rw [if_pos hb] at hres ⊢
      have ht1 : t1 = s := hext rfl
      rw [ht1] at hres1 hmc hq2
      have hdef : ∀ x : St, ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run x).2 =
          ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run x).2 := fun _ => rfl
      rw [hdef] at hres ⊢
      obtain ⟨hAV, hLI, hIw, hIbe, hsupp, hwf⟩ := hA p dir sticky true r s hLs hres1 hmc
      obtain ⟨-, -, hlen, -, -, -⟩ := resolve_facts s p dir true r hres1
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
        have hW : ∃ G2, AV 0 G2 I.view (wr I p (BS.piston sticky dir true)).view ∧
            (3 * r.toPush.length + (if (true && r.toPush != [] && s.world p == BS.piston sticky dir true) = true then 3 else 0)
              + G2 = 3 * (r.toPush.length + (if r.toPush.length = 0 then 0 else 1))) := by
          by_cases hS : r.toPush = []
          · refine ⟨0, AV_edit _ _ p 0 hcr hNC (fun _ => ⟨hRealI, ?_⟩) (fun h => absurd h (by omega)), ?_⟩
            · cases e
              · have : I.view.w p = 0 := by
                  apply w_zero_of
                  · exact hnm
                  · intro a b h; have : I.world p = _ := h; rw [hIp] at this; cases this
                omega
              · rw [wr_self_view I p _ (by rw [hIp])]; exact Nat.le_refl _; 
            · simp [hS]
          · have hSne : r.toPush.length ≠ 0 := fun h => hS (List.length_eq_zero_iff.1 h)
            obtain ⟨hw1, hw2⟩ := hwf rfl hS
            have h3 := hw2 true
            cases e
            · refine ⟨3, AV_edit _ _ p 3 hcr hNC (fun _ => ⟨hRealI, ?_⟩) (fun _ => hrealwr), ?_⟩
              · have h3' : (wr I p (BS.piston sticky dir true)).view.w p = 3 := by simpa using h3
                rw [h3']; simp [hst] at hw1; omega
              · simp [hst, hS, hSne]; omega
            · refine ⟨0, AV_edit _ _ p 0 hcr hNC (fun _ => ⟨hRealI, ?_⟩) (fun h => absurd h (by omega)), ?_⟩
              · have h3' : (wr I p (BS.piston sticky dir true)).view.w p = 3 := by simpa using h3
                rw [h3']; simp [hst] at hw1; omega
              · simp [hst, hS, hSne]; omega
        obtain ⟨G2, hW1, hG⟩ := hW
        have hW2 : AV 0 0 (wr I p (BS.piston sticky dir true)).view F.view := AV_of_Qs hq3
        have hsupp1 : ∀ q, (wr I p (BS.piston sticky dir true)).view.world q ≠ .air →
            I.view.world q ≠ .air ∨ F.view.world q ≠ .air := by
          intro q hq
          by_cases hqp : q = p
          · subst hqp; left; show I.world q ≠ _; rw [hIp]; intro h; cases h
          · left
            have : (wr I p (BS.piston sticky dir true)).view.world q = I.view.world q := by
              simp [wr, updFun, St.view, hqp]
            rwa [this] at hq
        have hIF := hC 0 G2 0 0 _ _ _ hW1 hW2 hsupp1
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
        have hAll := hC _ _ _ _ _ _ _ hAV hIF hsupp2
        have hacq := Acq_of_AV hFall hAll
        refine ⟨r.toPush.length, (if r.toPush.length = 0 then 0 else 1), ?_, ?_⟩
        · split <;> omega
        · rw [Acq_iff]
          have := hacq.mono (G' := 3 * (r.toPush.length + (if r.toPush.length = 0 then 0 else 1))) (by omega)
          simpa using this

theorem extFrom' : QsSetBlock → MbSplit → AVcomp → MbCoreAV' → ExtFact := by
  intro hQ hM hC hA n sticky dir e p b1 s hst hinv hh hoos hsig hres hz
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
      exact ⟨0, 0, by omega, acct_of_qs hq (by simpa using hFm)⟩
    · rw [if_pos hb] at hres ⊢
      have ht1 : t1 = s := hext rfl
      rw [ht1] at hres1 hmc hq2
      have hdef : ∀ x : St, ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run x).2 =
          ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run x).2 := fun _ => rfl
      rw [hdef] at hres ⊢
      obtain ⟨hAV, hLI, -, hIw, hIbe, hsupp, hwf⟩ := hA p dir sticky true r s hLs hBe hpa hres1 hmc
      obtain ⟨-, -, hlen, -, -, -⟩ := resolve_facts s p dir true r hres1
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
        have hW : ∃ G2, AV 0 G2 I.view (wr I p (BS.piston sticky dir true)).view ∧
            (3 * r.toPush.length + (if (true && r.toPush != [] && s.world p == BS.piston sticky dir true) = true then 3 else 0)
              + G2 = 3 * (r.toPush.length + (if r.toPush.length = 0 then 0 else 1))) := by
          by_cases hS : r.toPush = []
          · refine ⟨0, AV_edit _ _ p 0 hcr hNC (fun _ => ⟨hRealI, ?_⟩) (fun h => absurd h (by omega)), ?_⟩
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
            · refine ⟨3, AV_edit _ _ p 3 hcr hNC (fun _ => ⟨hRealI, ?_⟩) (fun _ => hrealwr), ?_⟩
              · have h3' : (wr I p (BS.piston sticky dir true)).view.w p = 3 := by simpa using h3
                rw [h3']; simp [hst] at hw1; omega
              · simp [hst, hS, hSne]; omega
            · refine ⟨0, AV_edit _ _ p 0 hcr hNC (fun _ => ⟨hRealI, ?_⟩) (fun h => absurd h (by omega)), ?_⟩
              · have h3' : (wr I p (BS.piston sticky dir true)).view.w p = 3 := by simpa using h3
                rw [h3']; simp [hst] at hw1; omega
              · simp [hst, hS, hSne]; omega
        obtain ⟨G2, hW1, hG⟩ := hW
        have hW2 : AV 0 0 (wr I p (BS.piston sticky dir true)).view F.view := AV_of_Qs hq3
        have hsupp1 : ∀ q, (wr I p (BS.piston sticky dir true)).view.world q ≠ .air →
            I.view.world q ≠ .air ∨ F.view.world q ≠ .air := by
          intro q hq
          by_cases hqp : q = p
          · subst hqp; left; show I.world q ≠ _; rw [hIp]; intro h; cases h
          · left
            have : (wr I p (BS.piston sticky dir true)).view.world q = I.view.world q := by
              simp [wr, updFun, St.view, hqp]
            rwa [this] at hq
        have hIF := hC 0 G2 0 0 _ _ _ hW1 hW2 hsupp1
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
        have hAll := hC _ _ _ _ _ _ _ hAV hIF hsupp2
        have hacq := Acq_of_AV hFall hAll
        refine ⟨r.toPush.length, (if r.toPush.length = 0 then 0 else 1), ?_, ?_⟩
        · split <;> omega
        · rw [Acq_iff]
          have := hacq.mono (G' := 3 * (r.toPush.length + (if r.toPush.length = 0 then 0 else 1))) (by omega)
          simpa using this


theorem extFact_of_parts (h1 : QsSetBlock) (h2 : MbSplit) : ExtFact :=
  extFrom' h1 h2 avComp mbCoreAV'

end UM.Speed
#print axioms UM.Speed.extFrom
#print axioms UM.Speed.extFact_of_parts
