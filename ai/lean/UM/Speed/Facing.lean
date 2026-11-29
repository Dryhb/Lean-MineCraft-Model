/-
  UM.Speed.Facing : useful pistons face along the travel axis [P].
  `ext_facing`: in an axis-only event (every new non-source moving block moves along d's axis), a piston extension
  that moves at least one block faces d or −d. (Extracted from the `haxD` step of `ext_frozen`.)
-/
import UM.Speed.Lift2Ret

namespace UM.Speed
open UM UM.Speed.X UM.Speed.Ret

theorem ext_facing (d : Dir) (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hst : s.world p = .piston sticky dir e) (hinv : Inv s) (hsig : s.pistonSignal p dir = true)
    (hres : ((pistonEv n sticky dir p 0 b1).run s).2.oos = none)
    (hax : AxisStep d.axis s ((pistonEv n sticky dir p 0 b1).run s).2)
    (r : RSt) (hr : resolve s p dir true = some (true, r)) (hne : r.toPush ≠ [])
    (hmv : ((moveBlocks n p dir sticky true).run s).1 = true) : dir.axis = d.axis := by
  have hLs : LiveMv s := liveMv_of_inv hinv
  have hBe : BeOK s := ⟨hinv.mapSize, fun p id h hr => (hinv.mapLive p id h hr).1⟩
  have hpa : s.world p ≠ .air := by rw [hst]; intro h; cases h
  rw [run_pistonEv_ext n sticky dir p b1 s hsig] at hres hax
  rw [if_pos hmv] at hres hax
  have hoosM : ((moveBlocks n p dir sticky true).run s).2.oos = none :=
    oos_back (frame_sb n _ _ _ _ _ _) hres
  cases n with
  | zero =>
    exfalso
    have h0 : moveBlocks 0 p dir sticky true = outOfFuel := by rw [moveBlocks.eq_1]
    have h2 := outOfFuel_oos (α := Bool) s
    rw [← h0] at h2
    rw [hoosM] at h2; simp at h2
  | succ m =>
    rcases mbSplit m p dir sticky true s hLs with h | ⟨hb, hq⟩ | ⟨hb, t1, r1, hq1, hext, hl1, hres1, hmc, hq2⟩
    · rw [hoosM] at h; simp at h
    · rw [hmv] at hb; cases hb
    · have ht1 : t1 = s := hext rfl
      rw [ht1] at hres1 hmc hq2
      have hrr : r1 = r := by rw [hr] at hres1; simp at hres1; exact hres1.symm
      subst hrr
      have hdef : ∀ x : St, ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run x).2 =
          ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run x).2 := fun _ => rfl
      rw [hdef] at hres hax
      obtain ⟨-, hLI, -, hIw, -, -, -⟩ := mbCoreAV' p dir sticky true r1 s hLs hBe hpa hres1 hmc
      generalize hI : ((mbCore p dir sticky true r1).run s).2 = I at *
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
      rcases qsSetBlock m .pistonExtended p (BS.piston sticky dir true) 67 512 I Ms hq2 hLI hbe hvac with h | hq3
      · rw [hres] at h; simp at h
      · generalize hF : ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run Ms).2 = F at *
        obtain ⟨-, id, hge, be, hbe', hsrc, hdir⟩ := mbCore_fresh p dir sticky true r1 s hne
        rw [hI] at hbe'
        have hFb : F.bes = I.bes := by rw [hq3.1]; rfl
        have hlt : id < F.bes.size := by rw [hFb]; exact (Array.getElem?_eq_some_iff.1 hbe').1
        have hget : F.bes[id] = be := by
          have := (Array.getElem?_eq_some_iff.1 hbe').2
          simp only [hFb]; exact this
        have := hax id hge hlt (by rw [hget]; exact hsrc)
        rw [hget, hdir] at this; exact this

/-- the facing itself: facing d or −d. -/
theorem ext_facing_pm (d : Dir) (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hst : s.world p = .piston sticky dir e) (hinv : Inv s) (hsig : s.pistonSignal p dir = true)
    (hres : ((pistonEv n sticky dir p 0 b1).run s).2.oos = none)
    (hax : AxisStep d.axis s ((pistonEv n sticky dir p 0 b1).run s).2)
    (r : RSt) (hr : resolve s p dir true = some (true, r)) (hne : r.toPush ≠ [])
    (hmv : ((moveBlocks n p dir sticky true).run s).1 = true) : dir = d ∨ dir = d.opp :=
  axis_cases (ext_facing d n sticky dir e p b1 s hst hinv hsig hres hax r hr hne hmv)

/-- PULLS [P]: a sticky pull (moveBlocks retracting, from the state u after the retraction prefix) in an axis-only
    event is quiet (moves nothing), or its resolve (after the head is removed) moves something only if the piston
    faces along d's axis. (Extracted from the `haxD` step of `pull_frozen`.) -/
theorem pull_facing (d : Dir) (m : Nat) (dir : Dir) (p : Pos) (s u : St) (hgsu : GS u)
    (hoos : ((moveBlocks (m+1) p dir true false).run u).2.oos = none)
    (hax : AxisStep d.axis s ((moveBlocks (m+1) p dir true false).run u).2) (hsz : s.bes.size ≤ u.bes.size) :
    Qs u ((moveBlocks (m+1) p dir true false).run u).2 ∨
      ∃ t1 r, Qs u t1 ∧ resolve t1 p dir false = some (true, r) ∧ (r.toPush ≠ [] → dir.axis = d.axis) := by
  have hLive : LiveMv u := fun q hq' => hgsu.gm q hq'
  have hBeOK : BeOK u := ⟨fun q id h => hgsu.sz q id h, fun q id h hr => hgsu.gp q _ (beAt_of_live u q id h hr)⟩
  rcases mbSplit' m p dir true false u hLive hBeOK with h | ⟨-, hq2⟩ | ⟨-, t1, r, hqs1, -, -, hb1, hres, hmc, hq2⟩
  · rw [hoos] at h; simp at h
  · exact Or.inl hq2
  · refine Or.inr ⟨t1, r, hqs1, hres, fun hne => ?_⟩
    generalize hE : ((moveBlocks (m+1) p dir true false).run u).2 = E at *
    obtain ⟨-, id, hge, be, hbe', hsrc, hdir⟩ := mbCore_fresh p dir true false r t1 hne
    have hEb : E.bes = ((mbCore p dir true false r).run t1).2.bes := hq2.1
    have hlt : id < E.bes.size := by rw [hEb]; exact (Array.getElem?_eq_some_iff.1 hbe').1
    have hget : E.bes[id] = be := by
      have := (Array.getElem?_eq_some_iff.1 hbe').2
      simp only [hEb]; exact this
    have hsz1 : t1.bes.size = u.bes.size := by rw [hqs1.1]
    have := hax id (by omega) hlt (by rw [hget]; exact hsrc)
    rw [hget, hdir] at this; exact this

end UM.Speed
#print axioms UM.Speed.ext_facing_pm
#print axioms UM.Speed.pull_facing
