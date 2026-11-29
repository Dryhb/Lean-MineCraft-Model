/-
  UM.Speed.P2Ret : the retraction branch `RetFact` (piston event b0 ∈ {1,2}, signal off).
  Pieces: P2RetDec (decomposition of `pistonEv`), P2RetBE/P2RetFT/P2RetSB/P2RetR2 (block-entity bookkeeping,
  finalTick, setBlock-to-air, piston-to-moving), P2RetAV/P2RetPre/P2RetFinal (accounting and assembly).
  Result: `retFrom' : MbSplitB → MbCoreAV' → AVcomp → RetFact`  (`MbSplitB` = `MbSplit'` of P2Erase).
-/
import UM.Speed.P2RetFinal

namespace UM.Speed.Ret
open UM UM.Speed

theorem retFrom' : MbSplitB → MbCoreAV' → AVcomp → RetFact := by
  intro hS hC hA n sticky dir e p b0 b1 s hst hinv hh hoos hsig hb hres hz
  have hgs : GS s := GS_of_inv hinv
  have hF0 : Frame s ((pistonEv n sticky dir p b0 b1).run s).2 := by
    have := frame_ev (n+1) (BS.piston sticky dir e) p b0 b1 s
    rw [triggerEvent_piston] at this
    exact this
  obtain ⟨t1, h1⟩ : ∃ t1, t1 = ((retA n dir p).run s).2 := ⟨_, rfl⟩
  obtain ⟨t2, h2⟩ : ∃ t2, t2 = ((retP2a n sticky dir p).run t1).2 := ⟨_, rfl⟩
  obtain ⟨t3, h3⟩ : ∃ t3, t3 = ((retP2b sticky dir p b1).run t2).2 := ⟨_, rfl⟩
  obtain ⟨t4, h4⟩ : ∃ t4, t4 = ((retP3 n sticky dir p).run t3).2 := ⟨_, rfl⟩
  obtain ⟨tEnd, hT⟩ : ∃ tEnd, tEnd = ((retTail n sticky dir p b0).run t4).2 := ⟨_, rfl⟩
  have hEnd : ((pistonEv n sticky dir p b0 b1).run s).2 = tEnd := by
    rw [run_pistonEv_ret n sticky dir p b0 b1 s hsig hb, retBody_run, retRest_eq, hT, h4, h3, h2, h1]
    rfl
  rw [hEnd] at hres hz hF0 ⊢
  have F1 : Frame s t1 := by rw [h1]; exact frame_retA n dir p s
  have F2 : Frame t1 t2 := by rw [h2]; exact frame_retP2a n sticky dir p t1
  have F3 : Frame t2 t3 := by rw [h3]; exact frame_retP2b sticky dir p b1 t2
  have F4 : Frame t3 t4 := by rw [h4]; exact frame_retP3 n sticky dir p t3
  have F5 : Frame t4 tEnd := by rw [hT]; exact frame_retTail n sticky dir p b0 t4
  have noBad : ∀ t', Frame t' tEnd → (t'.oos.isSome = true ∨ zeroTicks s < zeroTicks t') → False := by
    intro t' hF hbad
    rcases hbad with hbad | hbad
    · have := hF.2.2 hbad; rw [hres] at this; simp at this
    · have := zeroTicks_mono hF.1; omega
  rcases prefix_spec' n sticky dir e p b1 s hgs hst t1 t2 t3 t4 h1 h2 h3 h4 with hb1 | hb2 | hpre
  · exact (noBad t1 (frame_trans F2 (frame_trans F3 (frame_trans F4 F5))) hb1).elim
  · exact (noBad t2 (frame_trans F3 (frame_trans F4 F5)) (Or.inl hb2)).elim
  · cases sticky
    · exact tail_nonsticky hst hpre hF0 hres hT
    · have hFs4 : Frame s t4 := frame_trans F1 (frame_trans F2 (frame_trans F3 F4))
      have hE : tEnd = ((tailS n dir p b0).run t4).2 := by rw [hT, retTail_true]
      refine tail_sticky hS hC hA hst hpre ?_ hF0 hFs4 hres hz hE
      intro hw
      obtain ⟨b, hmov, hbv, hext, hdir⟩ := w_ne_zero_two s.view p true dir e (by simpa [St.view] using hst) hw
      have hbv' : (s.beAt (p.rel dir 2)).map BE.v = some b := hbv
      obtain ⟨be, hbe, hbeq⟩ : ∃ be, s.beAt (p.rel dir 2) = some be ∧ be.v = b := by
        cases h : s.beAt (p.rel dir 2) with
        | none => rw [h] at hbv'; cases hbv'
        | some be => rw [h] at hbv'; exact ⟨be, rfl, Option.some.inj hbv'⟩
      have hne1 : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
      have hne2 : p.rel dir 2 ≠ p.rel dir := pos_ne_of_ne p dir 2 1 (by decide)
      obtain ⟨hcr, hba⟩ := hpre.kp (p.rel dir 2) hne1 hne2
      refine ⟨be, by rw [← hba]; exact hbe, ?_, ?_, ?_⟩
      · rw [← hbeq] at hdir; exact hdir
      · rw [← hbeq] at hext; exact hext
      · rw [← CR_isMoving hcr]; exact hmov

end UM.Speed.Ret

#print axioms UM.Speed.Ret.retFrom'
