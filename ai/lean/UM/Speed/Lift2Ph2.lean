/-
  UM.Speed.Lift2Ph2 : `FrozenPh2` [P] (every block event, then the whole block-event phase, keeps a piston-free row
  without sticky neighbours frozen), hence `FrozenTick` [P] and the piston-free-row bound with NO hypothesis.
-/
import UM.Speed.Lift2Ret
import UM.Speed.NoPiston

namespace UM.Speed
open UM UM.Speed.X UM.Speed.Ret

/-- ONE BLOCK EVENT [P]. -/
theorem ev_frozen (r0 : Pos) (d : Dir) (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St)
    (hst : s.world p = st) (hinv : Inv3' s)
    (hres : ((triggerEvent k st p b0 b1).run s).2.oos = none)
    (hz : zeroTicks ((triggerEvent k st p b0 b1).run s).2 = zeroTicks s)
    (hax : AxisStep d.axis s ((triggerEvent k st p b0 b1).run s).2)
    (hns : NSR r0 d s) (hnp : NoPisR r0 d s) : Frz r0 d s ((triggerEvent k st p b0 b1).run s).2 := by
  cases k with
  | zero =>
    exfalso
    rw [triggerEvent_zero] at hres
    have := outOfFuel_oos (α := Bool) s
    rw [hres] at this; simp at this
  | succ n =>
    cases st with
    | noteBlock i kk pw =>
      rw [triggerEvent.eq_3]; exact frz_view rfl hns hnp
    | moving sticky f =>
      rw [triggerEvent.eq_4]
      have hq : Qs s ((discard (getBE p) >>= fun _ => pure false : M Bool).run s).2 := Sq_getBE p s trivial
      exact frz_qs hq hns hnp
    | piston sticky dir e =>
      rw [triggerEvent_piston] at hres hz hax ⊢
      have hpR := piston_not_row hst hnp
      by_cases hsig : s.pistonSignal p dir = true
      · by_cases hb : b0 = 1 ∨ b0 = 2
        · rw [run_pistonEv_recheck n sticky dir p b0 b1 s hsig hb] at hres ⊢
          have hdef : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 =
              ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 := rfl
          rw [hdef] at hres ⊢
          cases n with
          | zero =>
            exfalso
            have : ((setBlock 0 .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2.oos.isSome = true := by
              rw [setBlock.eq_1]; exact outOfFuel_oos (α := Bool) s
            rw [hres] at this; simp at this
          | succ m =>
            have hbe : (s.world p).hasBE = false := by rw [hst]; rfl
            rcases qsSetBlock m .pistonRecheck p (BS.piston sticky dir true) 2 512 s s (Qs.refl s)
                (liveMv_of_inv hinv.1.toInv) hbe (by intro h; simp [BS.hasBE] at h) with h | hq
            · rw [hres] at h; simp at h
            · exact frz_trans (frz_wr s p _ (by rfl) (by rfl) hpR hns hnp) (fun ns np => frz_qs hq ns np)
        · by_cases h0 : b0 = 0
          · subst h0
            exact ext_frozen r0 d n sticky dir e p b1 s hst hinv.1.toInv hsig hres hax hns hnp
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact frz_view rfl hns hnp
      · have hsig' : s.pistonSignal p dir = false := by simpa using hsig
        by_cases hb : b0 = 1 ∨ b0 = 2
        · exact ret_frozen r0 d n sticky dir e p b0 b1 s hst hinv hsig' hb hres hz hax hns hnp
        · by_cases h0 : b0 = 0
          · subst h0
            rw [run_pistonEv_nosig n sticky dir p b1 s hsig']
            exact frz_view rfl hns hnp
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact frz_view rfl hns hnp
    | _ =>
      all_goals (
        rw [triggerEvent.eq_5 _ _ _ _ _ (by intro a b c h; cases h) (by intro a b c h; cases h) (by intro a b h; cases h)]
        exact frz_view rfl hns hnp)

theorem axis_split {ax : Axis} {a b c : St} (hA : AxisStep ax a c) (hR : RB b c) (hab : a.bes.size ≤ b.bes.size) :
    AxisStep ax a b ∧ AxisStep ax b c := by
  refine ⟨fun id hge hlt hsrc => ?_, fun id hge hlt hsrc => hA id (by omega) hlt hsrc⟩
  have hlt' : id < c.bes.size := by have := hR.1; omega
  have hf := hR.2 id hlt
  have eb : b.bes[id]! = b.bes[id] := getElem!_pos b.bes id hlt
  have ec : c.bes[id]! = c.bes[id] := getElem!_pos c.bes id hlt'
  rw [eb, ec] at hf
  have := hA id hge hlt' (by rw [hf.2.2.2.2, hsrc])
  rw [hf.2.2.1] at this; exact this

/-- THE BLOCK-EVENT PHASE [P]. -/
theorem rbe_frozen (r0 : Pos) (d : Dir) : ∀ k (a : St), Inv3' a →
    ((runBlockEvents k).run a).2.oos = none → zeroTicks ((runBlockEvents k).run a).2 = zeroTicks a →
    AxisStep d.axis a ((runBlockEvents k).run a).2 → NSR r0 d a → NoPisR r0 d a →
    Frz r0 d a ((runBlockEvents k).run a).2 := by
  intro k
  induction k with
  | zero =>
    intro a _ hres _ _ hns hnp
    rw [runBlockEvents.eq_1]; exact frz_view (view_of_same (same_oos a "fuel")) hns hnp
  | succ k ih =>
    intro a hinv hres hz hax hns hnp
    cases he : a.events with
    | nil => rw [np_rbe_nil k a he]; exact frz_view rfl hns hnp
    | cons e rest =>
      rw [np_rbe_cons k a e rest he] at hres hz hax ⊢
      generalize hA1 : ({ a with events := rest } : St) = a1 at hres hz hax ⊢
      have hi1 : Inv3' a1 := by
        rw [← hA1]; exact ⟨inv''_same hinv.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hinv.2⟩
      have F1 : Frz r0 d a a1 := frz_view (by rw [← hA1]; rfl) hns hnp
      have hza : zeroTicks a1 = zeroTicks a := by rw [← hA1]; rfl
      have hget : a1.world e.pos = a.get e.pos := by rw [← hA1]; rfl
      have hax1 : ∀ x, AxisStep d.axis a x → AxisStep d.axis a1 x := by rw [← hA1]; exact fun x h => h
      refine frz_trans F1 (fun ns1 np1 => ?_)
      by_cases hm : ((a.get e.pos).btype == e.type) = true
      · rw [if_pos hm] at hres hz hax ⊢
        generalize ha2 : ((triggerEvent k (a.get e.pos) e.pos e.b0 e.b1).run a1).2 = a2 at *
        have hF2 : Frame a2 ((runBlockEvents k).run a2).2 := frameSpec.2.1 k a2
        have hFe : Frame a1 a2 := by rw [← ha2]; exact frame_ev k _ _ _ _ a1
        have ho2 : a2.oos = none := oos_back hF2 hres
        have z1 := zt_mono hFe.1; have z2 := zt_mono hF2.1
        have hRe : RB a1 a2 := by rw [← ha2]; exact rb_triggerEvent k _ _ _ _ a1
        obtain ⟨ax1, ax2⟩ := axis_split (hax1 _ hax) (rb_phase2 k a2) hRe.1
        have hi2 : Inv3' a2 := by
          rw [← ha2]
          exact ⟨trigger_inv''_of mvEvent k _ _ _ _ a1 hi1.1 (by rw [ha2]; exact ho2),
            lowEvent' k _ _ _ _ a1 hi1.2 (by rw [ha2]; exact ho2)⟩
        have E := ev_frozen r0 d k (a.get e.pos) e.pos e.b0 e.b1 a1 hget hi1 (by rw [ha2]; exact ho2)
          (by rw [ha2]; omega) (by rw [ha2]; exact ax1) ns1 np1
        rw [ha2] at E
        exact frz_trans E (fun ns2 np2 => ih a2 hi2 hres (by omega) ax2 ns2 np2)
      · rw [if_neg hm] at hres hz hax ⊢
        exact ih a1 hi1 hres (by omega) (hax1 _ hax) ns1 np1

/-- FrozenPh2 [P]. -/
theorem frozenPh2 (r0 : Pos) (d : Dir) : FrozenPh2 r0 d := by
  intro n a hinv _ _ hres hnz hax hns hnp
  exact rbe_frozen r0 d n a hinv hres hnz hax hns hnp

/-- FrozenTick [P]. -/
theorem frozenTick (r0 : Pos) (d : Dir) : FrozenTick r0 d := frozenTick_of r0 d (frozenPh2 r0 d)

/-- PISTON-FREE ROW ⇒ m ≥ 2 AT THE START [P, no hypothesis]: in a valid machine moving along d by v = k·d ≠ 0 with
    axis-only ticks, a row R holding a real block and no piston forces a slime / honey block in a neighbouring row,
    so |v|₁ (13 C − 24) ≤ 4 (C − 2) T. -/
theorem pistonFreeRow_final (r0 : Pos) (d : Dir) (s : St) (T : Nat) (k : Int)
    (hv : ValidFMI Inv3' s T ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (hk : k ≠ 0)
    (s' : St) (hr : UM.Facts3.ReachAx' d.axis T s s')
    (hobs : Obs.Eq s'.obs (s.obs.shift ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩))
    (L : List Pos) (hLn : L.Nodup) (hcs : ∀ p, s.world p ≠ .air → p ∈ L) (hc : Cov L s s')
    (q0 : Pos) (hq0 : InRow r0 d q0) (hreal : s.view.real q0 = true) (hnp : NoPisR r0 d s) :
    (⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩ : Vec).norm1 * (13 * cntK allT L s.view - 12 * 2) ≤
      4 * (cntK allT L s.view - 2) * T :=
  pistonFreeRow_bound2 r0 d (frozenTick r0 d) s T k hv hk s' hr hobs L hLn hcs hc q0 hq0 hreal hnp

end UM.Speed
#print axioms UM.Speed.frozenPh2
#print axioms UM.Speed.pistonFreeRow_final
