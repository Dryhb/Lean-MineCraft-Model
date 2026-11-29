/-
  UM.Speed.P2KLoop : the block-event loop with move records (K version of `p2Spec_ofI`).
-/
import UM.Speed.P2KEv
import UM.Speed.P2Loop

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
#print axioms UM.Speed.p2SpecK_ofI
