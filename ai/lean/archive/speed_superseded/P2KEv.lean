/-
  UM.Speed.P2KEv : K-versions of the small event-level lemmas of P2Ev, and the per-event interface.
-/
import UM.Speed.P2KShadow
import UM.Speed.P2Ev

namespace UM.Speed
open UM

/-- classes containing the pistons -/
def PK (k : BType → Bool) : Prop := k .piston = true ∧ k .stickyPiston = true

theorem sumK_nil (k : BType → Bool) : sumK k [] = 0 := rfl

theorem pk_cls {k : BType → Bool} (h : PK k) (sticky : Bool) (f : Dir) (e : Bool) :
    k (BS.piston sticky f e).btype = true := by
  cases sticky <;> simp [BS.btype, h.1, h.2]

/-- the per-event interface (K version of EvFactI). -/
def EvFactKI (I : St → Prop) : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → I s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none →
    zeroTicks (triggerEvent k st p b0 b1 |>.run s).2 = zeroTicks s →
    ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk →
      AcctK kk (sumK kk M) M.length 0 s (triggerEvent k st p b0 b1 |>.run s).2

theorem acctK_of_qs (kk : BType → Bool) {a b : St} (h : Qs a b) : AcctK kk 0 0 0 a b :=
  (AcqK_iff kk 0 0 a b).2 (by simpa using Qs.acqK0 kk h)

theorem acctK_refl (kk : BType → Bool) (a : St) : AcctK kk 0 0 0 a a :=
  (AcqK_iff kk 0 0 a a).2 (by simpa using AcqK.refl kk a)

theorem movesOK_nil : MovesOK [] := fun _ h => by cases h

theorem evK_nil {s b : St} (h : ∀ kk : BType → Bool, AcctK kk 0 0 0 s b) :
    ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk → AcctK kk (sumK kk M) M.length 0 s b :=
  ⟨[], movesOK_nil, fun kk _ => h kk⟩

theorem acq_editK {t t' : St} {p : Pos} {st : BS} (k : BType → Bool) (G : Nat) (h : Qs (wr t p st) t')
    (hF : Frame t t') (hp0 : NC t.view p)
    (hp : t'.view.realK k p = true → t.view.realK k p = true ∧ t.view.w p + G ≤ t'.view.w p)
    (hG : 0 < G → t'.view.realK k p = true) : AcqK k 0 G t t' :=
  AcqK_of_AVK hF (AVK_edit k t.view t'.view p G (hcr_of_wr h) hp0 hp hG)

theorem ev_recheckK (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (s : St)
    (hst : s.world p = BS.piston sticky dir e)
    (hres : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2.oos = none)
    (hfr : Frame s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2)
    (kk : BType → Bool) (hk : PK kk) :
    AcctK kk 0 0 0 s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 := by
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
      refine (AcqK_iff kk 0 0 s _).2 ?_
      have hnc : NC s.view p := by
        intro s' f' h'; exact absurd h' (by simp [St.view, hst])
      have hreal : s.view.real p = true := pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst)
      have hblk : s.view.blk p = BS.piston sticky dir e :=
        (blk_nm s.view p (by intro a b h'; simp [St.view, hst] at h')).trans (by simpa [St.view] using hst)
      have hrealK : s.view.realK kk p = true := realK_of hreal (by rw [hblk]; exact pk_cls hk sticky dir e)
      have := acq_editK (t := s) (t' := t') (p := p) (st := BS.piston sticky dir true) kk 0 h hfr hnc
        (fun hr => ⟨hrealK, ?_⟩) (fun h => absurd h (by omega))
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
          have := (cr_cell2K kk p hCRp hbep hz).2 hr
          omega


def ExtFactK : Prop :=
  ∀ n sticky dir e p b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = true →
    (pistonEv n sticky dir p 0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p 0 b1 |>.run s).2 = zeroTicks s →
    ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk →
      AcctK kk (sumK kk M) M.length 0 s (pistonEv n sticky dir p 0 b1 |>.run s).2

def RetFactK : Prop :=
  ∀ n sticky dir e p b0 b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = false → (b0 = 1 ∨ b0 = 2) →
    (pistonEv n sticky dir p b0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p b0 b1 |>.run s).2 = zeroTicks s →
    ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk →
      AcctK kk (sumK kk M) M.length 0 s (pistonEv n sticky dir p b0 b1 |>.run s).2

theorem evFactK_of (hE : ExtFactK) (hR : RetFactK) : EvFactKI Inv := by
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
            exact hE n sticky dir e p b1 s hst hinv hh hoos hsig hres hz
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact evK_nil (fun kk => acctK_refl kk s)
      · have hsig' : s.pistonSignal p dir = false := by simpa using hsig
        by_cases hb : b0 = 1 ∨ b0 = 2
        · exact hR n sticky dir e p b0 b1 s hst hinv hh hoos hsig' hb hres hz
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


end UM.Speed
#print axioms UM.Speed.evFactK_of
