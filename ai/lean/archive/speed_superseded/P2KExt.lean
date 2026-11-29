/-
  UM.Speed.P2KExt : the piston extension event for the class accounting (K version of `extFrom'`).
-/
import UM.Speed.P2KEv
import UM.Speed.P2ExtAsm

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
#print axioms UM.Speed.extFromK'
