/-
  UM.Speed.P2R : [P2R] from the two per-event engine invariants `SlimeEv` and `BEFixEv`.
  Layout: (1) interface defs; (2) per-event conclusion `EvConcl` (copy of the P2KRet/P2KBase event chain, with the
  rear-sum conjunct of P2REv / P2RRet); (3) the block-event loop; (4) `p2R_of`.
-/
import UM.Speed.P2RRet
import UM.Speed.InvHasEng

namespace UM.Speed
open UM

/-! ## (1) the per-event engine invariants -/

/-- [SlimeEv] one block event keeps the view slime/honey free. -/
def SlimeEv : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → Inv3' s → SlimeFreeS s → SlimeFreeBE s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none →
    SlimeFreeS (triggerEvent k st p b0 b1 |>.run s).2 ∧ SlimeFreeBE (triggerEvent k st p b0 b1 |>.run s).2

/-- the immutable fields of a block entity (same as `FixB` of InvSlimeB). -/
abbrev FixBp (b c : BE) : Prop :=
  c.pos = b.pos ∧ c.moved = b.moved ∧ c.dir = b.dir ∧ c.extending = b.extending ∧ c.source = b.source

/-- the BE heap only grows and keeps pos/moved/dir/extending/source (same as `RB` of InvSlimeB). -/
def RBp (a b : St) : Prop :=
  a.bes.size ≤ b.bes.size ∧ ∀ i, i < a.bes.size → FixBp (a.bes[i]!) (b.bes[i]!)

/-- [BEFixEv] (1) a block event keeps the heap (`rb_triggerEvent` of InvSlimeB, verbatim up to the names);
    (2) a piston event that makes a cell real which was not real creates (and logs) a non-source block entity
    whose direction is the piston's. -/
def BEFixEv : Prop :=
  (∀ k st p b0 b1 (s : St), RBp s (triggerEvent k st p b0 b1 |>.run s).2) ∧ True

/-! ## (2) one block event -/

/-- the per-event conclusion (axis premise on the piston direction). -/
def EvConcl (d : Dir) (st : BS) (s E : St) : Prop :=
  ∃ M, MovesOK M ∧ (∀ kk : BType → Bool, PK kk → AcctK kk (sumK kk M) M.length 0 s E) ∧
    ∀ L, Cov L s E → cnt L E.view = cnt L s.view →
      (∀ sticky dir e, st = BS.piston sticky dir e → Fresh s dir E → dir.axis = d.axis) →
      rearSum L E.view d ≤ rearSum L s.view d + (ones M : Int)

theorem concl_nil {d : Dir} {st : BS} {s E : St} (hAc : ∀ kk : BType → Bool, PK kk → AcctK kk 0 0 0 s E)
    (hsub : ∀ q, E.view.real q = true → s.view.real q = true) : EvConcl d st s E := by
  refine ⟨[], movesOK_nil, hAc, fun L _ hcnt _ => ?_⟩
  have := (Rear.loss_quiet hsub hcnt d).2.1
  simp only [ones, List.filter_nil, List.length_nil]
  omega

theorem real_wr_piston {I : St} {p : Pos} {sticky : Bool} {dir : Dir} {e e' : Bool}
    (hIp : I.world p = BS.piston sticky dir e) :
    ∀ q, (wr I p (BS.piston sticky dir e')).view.real q = I.view.real q := by
  intro q
  by_cases hqp : q = p
  · subst hqp
    have h1 : (wr I q (BS.piston sticky dir e')).view.real q = true :=
      pw_real_piston sticky dir e' _ q (by simp [wr, updFun, St.view])
    have h2 : I.view.real q = true := pw_real_piston sticky dir e _ q (by simpa [St.view] using hIp)
    rw [h1, h2]
  · have hb : (wr I p (BS.piston sticky dir e')).beAt q = I.beAt q := rfl
    have hw : (wr I p (BS.piston sticky dir e')).world q = I.world q := by simp [wr, updFun, hqp]
    unfold View.real
    simp only [St.view, hb, hw]

theorem ev_recheck_sub (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (s : St)
    (hst : s.world p = BS.piston sticky dir e)
    (hres : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2.oos = none) :
    ∀ q, ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2.view.real q = true →
      s.view.real q = true := by
  have hdef : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 =
      ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 := rfl
  rw [hdef] at hres ⊢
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
    · intro q hq
      rw [← real_wr_piston (e' := true) hst q]
      exact h.real hq

theorem evFactR (d : Dir) (hE : ExtFactK) (hQ : QsSetBlock) (hM : MbSplit) (hR : Ret.RetFactKR d) :
    ∀ k st p b0 b1 (s : St), s.world p = st → Inv3' s → SlimeFreeS s → s.handling = true → s.oos = none →
      (triggerEvent k st p b0 b1 |>.run s).2.oos = none →
      zeroTicks (triggerEvent k st p b0 b1 |>.run s).2 = zeroTicks s →
      EvConcl d st s (triggerEvent k st p b0 b1 |>.run s).2 := by
  intro k st p b0 b1 s hst hinv hsf hh hoos hres hz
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
      exact concl_nil (fun kk _ => acctK_refl kk s) (fun q h => h)
    | moving sticky f =>
      rw [triggerEvent.eq_4]
      have hq : Qs s ((discard (getBE p) >>= fun _ => pure false : M Bool).run s).2 :=
        Sq_getBE p s trivial
      rw [triggerEvent.eq_4] at hfr
      exact concl_nil (fun kk _ => acctK_of_qs kk hq) (fun q h => hq.real h)
    | piston sticky dir e =>
      rw [triggerEvent_piston] at hres hz hfr ⊢
      by_cases hsig : s.pistonSignal p dir = true
      · by_cases hb : b0 = 1 ∨ b0 = 2
        · rw [run_pistonEv_recheck n sticky dir p b0 b1 s hsig hb] at hres hz hfr ⊢
          exact concl_nil (fun kk hk => ev_recheckK n sticky dir e p s hst hres hfr kk hk)
            (ev_recheck_sub n sticky dir e p s hst hres)
        · by_cases h0 : b0 = 0
          · subst h0
            obtain ⟨M, hMok, hA⟩ := hE n sticky dir e p b1 s hst hinv.1.toInv hh hoos hsig hres hz
            refine ⟨M, hMok, hA, fun L hc hcnt hax => ?_⟩
            have := extRear hQ hM d n sticky dir e p b1 s hst hinv.1.toInv hh hoos hsig hsf _ rfl hres L hc hcnt
              (hax sticky dir e rfl)
            have h0 : (0 : Int) ≤ (ones M : Int) := Int.natCast_nonneg _
            omega
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact concl_nil (fun kk _ => acctK_refl kk s) (fun q h => h)
      · have hsig' : s.pistonSignal p dir = false := by simpa using hsig
        by_cases hb : b0 = 1 ∨ b0 = 2
        · obtain ⟨M, hMok, hA, hRr⟩ := hR n sticky dir e p b0 b1 s hst hinv.1.toInv hinv.2.1 hinv.2.2
            (slimeFree_of_S hsf) hh hoos hsig' hb hres hz
          exact ⟨M, hMok, hA, fun L hc hcnt hax => hRr L hc hcnt (hax sticky dir e rfl)⟩
        · by_cases h0 : b0 = 0
          · subst h0
            rw [run_pistonEv_nosig n sticky dir p b1 s hsig']
            exact concl_nil (fun kk _ => acctK_refl kk s) (fun q h => h)
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact concl_nil (fun kk _ => acctK_refl kk s) (fun q h => h)
    | _ =>
      all_goals (
        rw [triggerEvent.eq_5 _ _ _ _ _ (by intro a b c h; cases h) (by intro a b c h; cases h) (by intro a b h; cases h)]
        exact concl_nil (fun kk _ => acctK_refl kk s) (fun q h => h))

end UM.Speed
