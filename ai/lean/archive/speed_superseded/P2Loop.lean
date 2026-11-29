/-
  UM.Speed.P2Loop : the block-event loop.  From a per-event accounting statement (hEv) and invariant
  preservation (hInv) derive `P2Spec`.
-/
import UM.Speed.P2Acq

namespace UM.Speed
open UM

/-- accounting for one block event (what the operational analysis has to deliver). -/
def EvFactI (I : St → Prop) : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → I s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none →
    zeroTicks (triggerEvent k st p b0 b1 |>.run s).2 = zeroTicks s →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (triggerEvent k st p b0 b1 |>.run s).2

/-- one block event preserves the invariant. -/
def EvInvI (I : St → Prop) : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → I s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none → I (triggerEvent k st p b0 b1 |>.run s).2

theorem zeroTicks_mono {a b : St} (h : Ext a b) : zeroTicks a ≤ zeroTicks b := by
  obtain ⟨new, e⟩ := h
  unfold zeroTicks; rw [e, List.filter_append, List.length_append]; omega

theorem frame_ev (k st p b0 b1) (s : St) : Frame s (triggerEvent k st p b0 b1 |>.run s).2 :=
  (engP frameTickOK.toPrimOK k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

theorem hand_ev (k st p b0 b1) (s : St) : (triggerEvent k st p b0 b1 |>.run s).2.handling = s.handling :=
  (engP hrTickOK.toPrimOK k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

theorem inv_events {s : St} (rest : List BEvent) (h : Inv s) : Inv { s with events := rest } := by
  obtain ⟨a, b, c, d, e, f, g, h8⟩ := h
  exact ⟨a, b, c, d, e, f, g, h8⟩

theorem rbe_nil (k : Nat) (s : St) (h : s.events = []) : (runBlockEvents (k+1)).run s = ((), s) := by
  rw [runBlockEvents.eq_2, getA']
  simp only [h]
  rfl

theorem rbe_cons (k : Nat) (s : St) (e : BEvent) (rest : List BEvent) (h : s.events = e :: rest) :
    (runBlockEvents (k+1)).run s = (runBlockEvents k).run
      (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) := by
  rw [runBlockEvents.eq_2]
  simp [StateT.run_bind, StateT.run_get, StateT.run_modify, h, getS, discard, Functor.mapConst]
  by_cases hc : (s.get e.pos).btype = e.type
  · have hc' : (s.world e.pos).btype = e.type := hc
    simp [hc', St.get, StateT.run_bind, StateT.map, Function.const]
    rfl
  · have hc' : ¬ (s.world e.pos).btype = e.type := hc
    simp [hc', St.get, StateT.run_bind]

abbrev EvFact : Prop := EvFactI Inv
abbrev EvInv : Prop := EvInvI Inv

theorem p2Spec_ofI (I : St → Prop) (hevI : ∀ (s : St) (rest : List BEvent), I s → I { s with events := rest })
    (hE : EvFactI I) (hI : EvInvI I) :
    ∀ n (s : St), I s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
      ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (ph2 n s) := by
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
      exact ⟨0, 0, by omega, (Acq_iff 0 0 s s).2 (Acq.refl s)⟩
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
          ∃ S P, S ≤ 12 * P ∧ Acq S (3 * (S + P)) s s2 := by
        by_cases hc : (s.get e.pos).btype = e.type
        · rw [if_pos hc] at hs2
          have hF2 := frame_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
          rw [hs2] at hF2
          have hzm2 := zeroTicks_mono hF2.1
          have hnz2 : zeroTicks s2 = zeroTicks { s with events := rest } := by omega
          have hev1 := hE k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl (hevI s rest hinv) hh hoos
            (by rw [hs2]; exact hoos2') (by rw [hs2]; exact hnz2)
          rw [hs2] at hev1
          obtain ⟨S, P, hSP, hAc⟩ := hev1
          refine ⟨?_, ?_, frame_trans hF1 hF2, by omega, S, P, hSP, ?_⟩
          · have := hI k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl (hevI s rest hinv) hh hoos
              (by rw [hs2]; exact hoos2')
            rw [hs2] at this; exact this
          · have := hand_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
            rw [hs2] at this; rw [this]; exact hh
          · have hA1 : Acq 0 0 s { s with events := rest } :=
              Qs.acq0 (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl)
            have := Acq.comp hA1 ((Acq_iff S P _ _).1 hAc) hF1 hF2
            simpa using this
        · rw [if_neg hc] at hs2
          subst hs2
          refine ⟨hevI s rest hinv, hh, hF1, hz1, 0, 0, by omega, ?_⟩
          simpa using (Qs.acq0 (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl))
      obtain ⟨hi2, hh2, hF12, hz2, S1, P1, hS1, hA1⟩ := main
      obtain ⟨S2, P2, hS2, hA2⟩ := ih s2 hi2 hh2 hoos2' hoos2 (by unfold NZ; omega)
      refine ⟨S1 + S2, P1 + P2, by omega, (Acq_iff _ _ _ _).2 ?_⟩
      have := Acq.comp hA1 ((Acq_iff S2 P2 _ _).1 hA2) hF12 hFin
      have e3 : 3 * (S1 + P1) + 3 * (S2 + P2) = 3 * (S1 + S2 + (P1 + P2)) := by omega
      rw [e3] at this
      exact this

theorem p2Spec_of (hE : EvFact) (hI : EvInv) : P2Spec :=
  fun n s => p2Spec_ofI Inv (fun s rest h => inv_events rest h) hE hI n s

end UM.Speed
