/-
  UM.Speed.P2KFinal : `p2K3'_of` : the block-event accounting for the class-restricted density bound.
  Invariant Inv3' = Inv'' + LowOK (live BE: progressO ≤ 1) + HasLv (mapped live BE has its level).
-/
import UM.Speed.P2KRet
import UM.Speed.P2KExt
import UM.Speed.P2KLoop
import UM.Speed.Final

namespace UM.Speed
open UM

/-- LowOK plus: every mapped live block entity carries a level (true in every reachable state). -/
def LowOK' (s : St) : Prop := LowOK s ∧ Ret.HasLv s

def Inv3' (s : St) : Prop := Inv'' s ∧ LowOK' s

def LowEvent' : Prop := ∀ k st p b0 b1 (s : St), LowOK' s → ((triggerEvent k st p b0 b1).run s).2.oos = none →
  LowOK' ((triggerEvent k st p b0 b1).run s).2

def P2K3' : Prop :=
  ∀ n s, Inv3' s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
    ∃ M, MovesOK M ∧ ∀ k, k .piston = true → k .stickyPiston = true →
      AcctK k (sumK k M) M.length 0 s (ph2 n s)

theorem evFactK3_of (hE : ExtFactK) (hR : Ret.RetFactK3) : EvFactKI Inv3' := by
  intro k st p b0 b1 s hst hinv hh hoos hres hz
  cases k with
  | zero =>
    exfalso
    rw [triggerEvent_zero] at hres
    have := outOfFuel_oos (α := Bool) s
    rw [hres] at this; simp at this
  | succ n =>
    have hfr := frame_ev (n+1) st p b0 b1 s
    cases st with
    | noteBlock i kk pw =>
      rw [triggerEvent.eq_3]
      exact evK_nil (fun kk => acctK_refl kk s)
    | moving sticky f =>
      rw [triggerEvent.eq_4]
      have hq : Qs s ((discard (getBE p) >>= fun _ => pure false : M Bool).run s).2 :=
        Sq_getBE p s trivial
      rw [triggerEvent.eq_4] at hfr
      exact evK_nil (fun kk => acctK_of_qs kk hq)
    | piston sticky dir e =>
      rw [triggerEvent_piston] at hres hz hfr ⊢
      by_cases hsig : s.pistonSignal p dir = true
      · by_cases hb : b0 = 1 ∨ b0 = 2
        · -- recheck
          rw [run_pistonEv_recheck n sticky dir p b0 b1 s hsig hb] at hres hz hfr ⊢
          exact ⟨[], movesOK_nil, fun kk hk => ev_recheckK n sticky dir e p s hst hres hfr kk hk⟩
        · by_cases h0 : b0 = 0
          · subst h0
            exact hE n sticky dir e p b1 s hst hinv.1.toInv hh hoos hsig hres hz
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact evK_nil (fun kk => acctK_refl kk s)
      · have hsig' : s.pistonSignal p dir = false := by simpa using hsig
        by_cases hb : b0 = 1 ∨ b0 = 2
        · exact hR n sticky dir e p b0 b1 s hst hinv.1.toInv hinv.2.1 hinv.2.2 hh hoos hsig' hb hres hz
        · by_cases h0 : b0 = 0
          · subst h0
            rw [run_pistonEv_nosig n sticky dir p b1 s hsig']
            exact evK_nil (fun kk => acctK_refl kk s)
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact evK_nil (fun kk => acctK_refl kk s)
    | _ =>
      all_goals (
        rw [triggerEvent.eq_5 _ _ _ _ _ (by intro a b c h; cases h) (by intro a b c h; cases h) (by intro a b h; cases h)]
        exact evK_nil (fun kk => acctK_refl kk s))



theorem evFactK3 : EvFactKI Inv3' :=
  evFactK3_of (extFromK' qsSetBlock mbSplit mbCoreAVK')
    (Ret.retFromK' (fun n p dir sticky ext t h1 h2 => mbSplit' n p dir sticky ext t h1 h2) mbCoreAVK')

theorem p2K3'_of (hL : LowEvent') : P2K3' := by
  intro n s hi hh ho h2 hnz
  obtain ⟨M, hM, hA⟩ := p2SpecK_ofI Inv3'
    (fun s rest h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h.2⟩) evFactK3
    (fun k st p b0 b1 s _ hi _ _ ho =>
      ⟨trigger_inv''_of mvEvent k st p b0 b1 s hi.1 ho, hL k st p b0 b1 s hi.2 ho⟩) n s hi hh ho h2 hnz
  exact ⟨M, hM, fun k h1 h2' => hA k ⟨h1, h2'⟩⟩

def HasLvEvent : Prop := ∀ k st p b0 b1 (s : St), Ret.HasLv s → ((triggerEvent k st p b0 b1).run s).2.oos = none →
  Ret.HasLv ((triggerEvent k st p b0 b1).run s).2

/-- the requested form: P2K3 from LowEvent, plus the `HasLv` side invariant (mapped live BE has its level;
    to be folded into `LowOK`). -/
theorem p2K3_of (hL : LowEvent) (hH : HasLvEvent) (hI : ∀ s, Inv3 s → Ret.HasLv s) : P2K3 :=
  fun n s hi hh ho h2 hnz =>
    p2K3'_of (fun k st p b0 b1 s h ho => ⟨hL k st p b0 b1 s h.1 ho, hH k st p b0 b1 s h.2 ho⟩) n s
      ⟨hi.1, hi.2, hI s hi⟩ hh ho h2 hnz

end UM.Speed
#print axioms UM.Speed.p2K3_of
