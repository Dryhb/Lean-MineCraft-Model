/-
  UM.Speed.SlimeFreeT : one tick (pre, ph1, ph2, mid, ph3) of a slime-free axis machine, and the chain over ReachAx.
-/
import UM.Speed.SlimeFreeA

namespace UM.Speed.X
open UM UM.Speed

theorem p3Ph (n : Nat) (s : St) (hI : Inv s) (hM : MvOK s) (hh : s.handling = false)
    (hs : s.oos = none) (hoos : (ph3 n s).oos = none) : Ph s (ph3 n s) := by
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
    exact ⟨hP'.size, hP'.wr, hP'.bm, hP'.fld, hP'.c1, hP'.c2, hP'.c3⟩
  · exfalso
    have : ({ ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } : St).oos.isSome = true := hos
    rw [hoos] at this; cases this

end UM.Speed.X

namespace UM.Speed
open UM

theorem tick_coreR (hP2R : P2R) (d : Dir)
    {n : Nat} {s a0 a1 a2 a3 a4 : St} (ha0 : a0 = pre s) (ha1 : a1 = ph1 n a0)
    (ha2 : a2 = ph2 n a1) (ha3 : a3 = mid a2) (ha4 : a4 = ph3 n a3) (hinv : Inv3' s)
    (hso : s.oos = none) (hso' : a4.oos = none) (hnz : zeroTicks a4 = zeroTicks s)
    (hsf : SlimeFreeS s) (hbe : SlimeFreeBE s) (hax4 : AxisStep d.axis s a4) :
    ∃ M, MovesOK M ∧ AcctK allT (sumK allT M) M.length 1 s a4 ∧ RearOK d (ones M) s a4 ∧
      Inv3' a4 ∧ a4.handling = false ∧ Frame s a4 := by
  have hF := frameSpec
  have hI := invSpecI3' lowPhases hasLvPhases
  have hH := handSpec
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
  have z1 := zt_mono f1.1
  have z2 := zt_mono f2.1
  have z0 : zeroTicks s ≤ zeroTicks a0 := zt_mono f0.1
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
  -- quiet / slime facts
  have q0 : Qs s a0 := by rw [ha0]; exact Qs.of_same rfl rfl rfl
  have q1 : Qs a0 a1 := by rw [ha1]; exact blockTicksPhase_sq n a0 trivial
  have sf0 : SlimeFreeS a0 := slime_qs q0 hsf
  have sf1 : SlimeFreeS a1 := slime_qs q1 sf0
  have P3h : X.Ph a3 a4 := by
    rw [ha4]; exact X.p3Ph n a3 hi3.1.toInv hi3.1.toInv.movedOK hl3 o4 (by rw [← ha4]; exact hso')
  -- the axis property of the block-event phase alone
  have hax2 : AxisStep d.axis a1 a2 := by
    intro id hge hlt hsrc
    have hs0 : a0.bes = s.bes := by rw [ha0]; rfl
    have hs1 : a1.bes.size = s.bes.size := by rw [q1.1, hs0]
    have hlt4 : id < a4.bes.size := by rw [P3h.size, ha3]; exact hlt
    have h4 := P3h.fld' id
    have e3 : a3.bes[id]! = a2.bes[id]! := by rw [ha3]; rfl
    have e2 : a2.bes[id]! = a2.bes[id] := getElem!_pos a2.bes id hlt
    have e4 : a4.bes[id]! = a4.bes[id] := getElem!_pos a4.bes id hlt4
    have := hax4 id (by omega) hlt4 (by rw [← e4, h4.2.2.2.1, e3, e2]; exact hsrc)
    rw [← e4, h4.2.2.1, e3, e2] at this
    exact this
  have be1 : SlimeFreeBE a1 := by
    have e : a1.bes = s.bes := by rw [q1.1, ha0]; rfl
    intro id hid; rw [e] at hid ⊢; exact hbe id hid
  obtain ⟨M, hM, A2, R2⟩ := hP2R n a1 d hi1 hl1 o2 (by rw [← ha2]; exact o3) (by rw [← ha2]; exact nz2) sf1 be1
    (by rw [← ha2]; exact hax2)
  refine ⟨M, hM, ?_, ?_, hi4, hl4, ?_⟩
  · have A0 : AcctK allT 0 0 0 s a0 := acctK_view (by rw [ha0]; rfl)
    have A1 : AcctK allT 0 0 0 a0 a1 := by
      have := p1K n a0 hi0.1 hl0 (by rw [ha0]; exact hso) (by rw [← ha1]; exact o2) (by rw [← ha1]; exact nz1) allT
      rw [← ha1] at this; exact this
    have A3 : AcctK allT 0 0 0 a2 a3 := acctK_view (by rw [ha3]; rfl)
    have A4 : AcctK allT 0 0 1 a3 a4 := by
      have := p3K n a3 hi3.1 hl3 o4 (by rw [← ha4]; exact hso') (by rw [← ha4]; exact nz3) allT
      rw [← ha4] at this; exact this
    have A2' : AcctK allT (sumK allT M) M.length 0 a1 a2 := by rw [ha2]; exact A2 allT rfl rfl
    have B1 := A0.comp A1 f0 f1.1
    have B2 := B1.comp A2' (frame_trans f0 f1) f2.1
    have B3 := B2.comp A3 (frame_trans (frame_trans f0 f1) f2) f3.1
    have B4 := B3.comp A4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
    exact B4.cast (by omega) (by omega) (by omega)
  · have r0 : RearOK d 0 s a0 := RearOK.of_real (fun p hp => Qs.real q0 hp)
    have r1 : RearOK d 0 a0 a1 := RearOK.of_real (fun p hp => Qs.real q1 hp)
    have r2 : RearOK d (ones M) a1 a2 := by
      refine RearOK.of_p2 (by rw [ha2]; exact A2 allT rfl rfl) ?_
      rw [ha2]; exact R2
    have r3 : RearOK d 0 a2 a3 := RearOK.of_real (fun p hp => by rw [ha3] at hp; exact hp)
    have r4 : RearOK d 0 a3 a4 := RearOK.of_real (fun p hp => P3h.real hp)
    have c1 := r0.comp r1 f0 f1.1
    have c2 := c1.comp r2 (frame_trans f0 f1) f2.1
    have c3 := c2.comp r3 (frame_trans (frame_trans f0 f1) f2) f3.1
    have c4 := c3.comp r4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
    have e : 0 + 0 + ones M + 0 + 0 = ones M := by omega
    rw [e] at c4; exact c4
  · exact frame_trans (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4

theorem tick_stepR (hP2R : P2R) (d : Dir) {s s' : St} (hw : WFI Inv3' s) (hs : StepNZT s s')
    (hsf : SlimeFreeS s) (hbe : SlimeFreeBE s) (hax : AxisStep d.axis s s') :
    ∃ M, MovesOK M ∧ AcctK allT (sumK allT M) M.length 1 s s' ∧ RearOK d (ones M) s s' ∧
      WFI Inv3' s' ∧ Frame s s' := by
  obtain ⟨⟨hso, n, hrun, hso'⟩, hnz⟩ := hs
  have hrun : s' = ph3 n (mid (ph2 n (ph1 n (pre s)))) := hrun.symm
  obtain ⟨M, hM, A, R, hi, hl, f⟩ := tick_coreR hP2R d (n := n) (s := s) (a0 := pre s)
    (a1 := ph1 n (pre s)) (a2 := ph2 n (ph1 n (pre s))) (a3 := mid (ph2 n (ph1 n (pre s))))
    (a4 := s') rfl rfl rfl rfl hrun hw.1 hso hso' hnz hsf hbe hax
  exact ⟨M, hM, A, R, ⟨hi, hl⟩, f⟩

theorem chainR (hP2R : P2R) (d : Dir) : ∀ (T : Nat) {s s' : St}, WFI Inv3' s → SlimeFreeS s → SlimeFreeBE s →
    ReachAx d.axis T s s' →
    ∃ M, MovesOK M ∧ AcctK allT (sumK allT M) M.length T s s' ∧ RearOK d (ones M) s s' ∧ Frame s s' := by
  intro T
  induction T with
  | zero =>
    intro s s' _ _ _ h
    have : s' = s := h
    subst this
    exact ⟨[], fun m hm => absurd hm (by simp), acctK_view rfl,
      ⟨fun L _ => Nat.le_refl _, fun L _ _ => by simp [ones]⟩, frame_refl _⟩
  | succ k ih =>
    intro s s' hw hsf hbe ⟨m, hs, hax, hsfm, hbem, hr⟩
    obtain ⟨M1, hM1, A1, R1, hwm, f1⟩ := tick_stepR hP2R d hw hs hsf hbe hax
    obtain ⟨M2, hM2, A2, R2, f2⟩ := ih hwm hsfm hbem hr
    refine ⟨M1 ++ M2, movesOK_append hM1 hM2, ?_, ?_, frame_trans f1 f2⟩
    · have := A1.comp A2 f1 f2.1
      rw [sumK_append, List.length_append]
      exact this.cast rfl rfl (Nat.add_comm _ _)
    · rw [ones_append]
      exact R1.comp R2 f1 f2.1

end UM.Speed
