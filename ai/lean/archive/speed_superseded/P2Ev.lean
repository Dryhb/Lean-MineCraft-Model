/-
  UM.Speed.P2Ev : accounting of one block event (`EvFact`), branch by branch.
-/
import UM.Speed.P2Loop
import UM.Speed.P2Op

namespace UM.Speed
open UM

theorem acct_of_qs {a b : St} (h : Qs a b) (hf : Frame a b) : Acct 0 0 0 a b := by
  have := Qs.acq0 h
  exact (Acq_iff 0 0 a b).2 (by simpa using this)

theorem acct_refl (a : St) : Acct 0 0 0 a a := (Acq_iff 0 0 a a).2 (by simpa using Acq.refl a)

theorem run_pistonEv_recheck (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) (t : St)
    (hs : t.pistonSignal p dir = true) (hb : b0 = 1 ∨ b0 = 2) :
    (pistonEv n sticky dir p b0 b1).run t =
      ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run t) := by
  unfold pistonEv
  rw [getA']
  have : (b0 == 1 || b0 == 2) = true := by rcases hb with h | h <;> simp [h]
  simp [hs, this, discard]
  rfl

theorem hcr_of_wr {t t' : St} {p : Pos} {st : BS} (h : Qs (wr t p st) t') :
    ∀ q, q ≠ p → CR (t.view.world q) (t'.view.world q) ∧ t.view.be q = t'.view.be q := by
  intro q hq
  refine ⟨?_, ?_⟩
  · have := h.2.2 q
    simpa [wr, updFun, hq, St.view] using this
  · have := h.2.1 q
    simp only [St.view]
    rw [this]; rfl

/-- a single edited cell, quiet elsewhere. -/
theorem acq_edit {t t' : St} {p : Pos} {st : BS} (G : Nat) (h : Qs (wr t p st) t') (hF : Frame t t')
    (hp0 : NC t.view p)
    (hp : t'.view.real p = true → t.view.real p = true ∧ t.view.w p + G ≤ t'.view.w p)
    (hG : 0 < G → t'.view.real p = true) : Acq 0 G t t' :=
  Acq_of_AV hF (AV_edit t.view t'.view p G (hcr_of_wr h) hp0 hp hG)

theorem run_pistonEv_nosig (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) (t : St)
    (hs : t.pistonSignal p dir = false) :
    (pistonEv n sticky dir p 0 b1).run t = (false, t) := by
  unfold pistonEv
  rw [getA']
  simp [hs]
  rfl

theorem run_pistonEv_other (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) (t : St)
    (h0 : b0 ≠ 0) (h1 : b0 ≠ 1) (h2 : b0 ≠ 2) :
    (pistonEv n sticky dir p b0 b1).run t = (true, t) := by
  unfold pistonEv
  rw [getA']
  simp [h0, h1, h2]
  rfl

theorem triggerEvent_zero (st : BS) (p : Pos) (b0 b1 : Nat) :
    triggerEvent 0 st p b0 b1 = outOfFuel := by
  rw [triggerEvent.eq_1]

theorem pw_real_piston (s : Bool) (f : Dir) (e : Bool) (V : View) (p : Pos) (h : V.world p = .piston s f e) :
    V.real p = true := by
  rw [real_of_nonmoving V p (by intro s' f' h'; rw [h] at h'; cases h')]; rw [h]; rfl

theorem ev_recheck (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (s : St)
    (hst : s.world p = BS.piston sticky dir e)
    (hres : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2.oos = none)
    (hfr : Frame s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2) :
    Acct 0 0 0 s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 := by
  have hdef : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 =
      ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 := rfl
  rw [hdef] at hres hfr ⊢
  cases n with
  | zero =>
    exfalso
    rw [setBlock.eq_1] at hres
    have h2 := outOfFuel_oos (α := Bool) s
    rw [hres] at h2; simp at h2
  | succ m =>
    have hb : (s.world p).hasBE = false := by rw [hst]; rfl
    rcases setBlock_spec m .pistonRecheck p (BS.piston sticky dir true) 2 512 s hb (fun h => by simp [BS.hasBE] at h) with h | h
    · exfalso; rw [hres] at h; simp at h
    · generalize ((setBlock (m+1) .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 = t' at h hfr ⊢
      refine (Acq_iff 0 0 s _).2 ?_
      have hnc : NC s.view p := by
        intro s' f' h'; exact absurd h' (by simp [St.view, hst])
      have hreal : s.view.real p = true := pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst)
      have := acq_edit (t := s) (t' := t') (p := p) (st := BS.piston sticky dir true) 0 h hfr hnc
        (fun hr => ⟨hreal, ?_⟩) (fun h => absurd h (by omega))
      · simpa using this
      · cases e
        · have : s.view.w p = 0 := by
            apply w_zero_of
            · intro a b h'; simp [St.view, hst] at h'
            · intro a b h'; simp [St.view, hst] at h'
          omega
        · have hCRp : CR (s.view.world p) (t'.view.world p) := by
            have := h.2.2 p
            simpa [wr, updFun, hst, St.view] using this
          have hbep : s.view.be p = t'.view.be p := by
            have := h.2.1 p
            simp only [St.view]; rw [this]; rfl
          have hz : ∀ z, (CR (s.view.world z) (t'.view.world z) ∧ s.view.be z = t'.view.be z) ∨ NC s.view z := by
            intro z
            by_cases hzp : z = p
            · subst hzp; exact Or.inl ⟨hCRp, hbep⟩
            · exact Or.inl (hcr_of_wr h z hzp)
          have := (cr_cell2 p hCRp hbep hz).2 hr
          omega

/-- remaining branch 1: the extension event `b0 = 0` with the piston signal on. -/
def ExtFact : Prop :=
  ∀ n sticky dir e p b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = true →
    (pistonEv n sticky dir p 0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p 0 b1 |>.run s).2 = zeroTicks s →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (pistonEv n sticky dir p 0 b1 |>.run s).2

/-- remaining branch 2: the retraction event `b0 ∈ {1,2}` with the piston signal off. -/
def RetFact : Prop :=
  ∀ n sticky dir e p b0 b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = false → (b0 = 1 ∨ b0 = 2) →
    (pistonEv n sticky dir p b0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p b0 b1 |>.run s).2 = zeroTicks s →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (pistonEv n sticky dir p b0 b1 |>.run s).2

theorem evFact_of (hE : ExtFact) (hR : RetFact) : EvFact := by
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
      exact ⟨0, 0, by omega, acct_refl s⟩
    | moving sticky f =>
      rw [triggerEvent.eq_4]
      refine ⟨0, 0, by omega, ?_⟩
      have hq : Qs s ((discard (getBE p) >>= fun _ => pure false : M Bool).run s).2 :=
        Sq_getBE p s trivial
      rw [triggerEvent.eq_4] at hfr
      exact acct_of_qs hq hfr
    | piston sticky dir e =>
      rw [triggerEvent_piston] at hres hz hfr ⊢
      by_cases hsig : s.pistonSignal p dir = true
      · by_cases hb : b0 = 1 ∨ b0 = 2
        · -- recheck
          rw [run_pistonEv_recheck n sticky dir p b0 b1 s hsig hb] at hres hz hfr ⊢
          exact ⟨0, 0, by omega, ev_recheck n sticky dir e p s hst hres hfr⟩
        · by_cases h0 : b0 = 0
          · subst h0
            exact hE n sticky dir e p b1 s hst hinv hh hoos hsig hres hz
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact ⟨0, 0, by omega, acct_refl s⟩
      · have hsig' : s.pistonSignal p dir = false := by simpa using hsig
        by_cases hb : b0 = 1 ∨ b0 = 2
        · exact hR n sticky dir e p b0 b1 s hst hinv hh hoos hsig' hb hres hz
        · by_cases h0 : b0 = 0
          · subst h0
            rw [run_pistonEv_nosig n sticky dir p b1 s hsig']
            exact ⟨0, 0, by omega, acct_refl s⟩
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact ⟨0, 0, by omega, acct_refl s⟩
    | _ =>
      all_goals (
        rw [triggerEvent.eq_5 _ _ _ _ _ (by intro a b c h; cases h) (by intro a b c h; cases h) (by intro a b h; cases h)]
        exact ⟨0, 0, by omega, acct_refl s⟩)

/-- P2 from the two remaining piston branches and invariant preservation. -/
theorem p2Spec_of_branches (hE : ExtFact) (hR : RetFact) (hI : EvInv) : P2Spec :=
  p2Spec_of (evFact_of hE hR) hI

end UM.Speed
#print axioms UM.Speed.p2Spec_of_branches
