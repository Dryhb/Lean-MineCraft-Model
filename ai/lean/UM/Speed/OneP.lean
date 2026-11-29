/-
  UM.Speed.OneP : a flying machine needs at least TWO pistons [P].
  If every piston of the start state (world cell, or block carried by a block entity, live or dead) is at one
  position P0 (`QPo P0 s`), the machine does not move: the invariant QPo P0 holds at every tick (InvOneP), so the
  pistons stay at P0; the end state is the start shifted by v, so a piston at P0 gives one at P0 + v, hence v = 0;
  with no piston at all, `noPiston_static`.
-/
import UM.Speed.InvOneP
import UM.Speed.NoPiston
import UM.Speed.SideRows

namespace UM.Speed
open UM

theorem qp_tick {P0 : Pos} (n : Nat) (s : St) (h : QPo P0 s) : QPo P0 ((serverTick n).run s).2 := by
  have hs' : ((serverTick n).run s).2 = ph3 n (mid (ph2 n (ph1 n (pre s)))) := rfl
  rw [hs']
  have h0 : QPo P0 (pre s) := h
  have h1 : QPo P0 (ph1 n (pre s)) := ph1_op n (pre s) h0
  have h2 : QPo P0 (ph2 n (ph1 n (pre s))) := ph2_op n _ h1
  have h3 : QPo P0 (mid (ph2 n (ph1 n (pre s)))) := h2
  exact ph3_op n _ h3

theorem qp_reach {P0 : Pos} : ∀ (T : Nat) {s s' : St}, QPo P0 s → ReachNZT T s s' → QPo P0 s' := by
  intro T
  induction T with
  | zero => intro s s' h hr; have : s' = s := hr; subst this; exact h
  | succ k ih =>
    intro s s' h ⟨m, hs, hr⟩
    obtain ⟨⟨_, n, hrun, _⟩, _⟩ := hs
    exact ih (by rw [← hrun]; exact qp_tick n s h) hr

/-- a real piston cell of the view (a moving cell: the piston it carries). -/
def PistAt (s : St) (q : Pos) : Prop := s.view.real q = true ∧ pistonT (s.view.blk q).btype = true

theorem pist_at {P0 : Pos} {s : St} (hI : Inv s) (h : QPo P0 s) {q : Pos} (hq : PistAt s q) : q = P0 := by
  obtain ⟨hr, hp⟩ := hq
  unfold View.blk at hp
  simp only [St.view] at hp
  split at hp
  · -- moving cell: the carried block of its live block entity
    split at hp
    · rename_i b hb
      obtain ⟨be, hbe, rfl⟩ := Option.map_eq_some_iff.1 hb
      unfold St.beAt at hbe
      split at hbe
      · rename_i id hid
        split at hbe
        · cases hbe
        · rename_i hl
          simp only [Option.some.injEq] at hbe; subst hbe
          have hpos := (hI.mapLive q id hid (by simpa using hl)).1
          have := gp_imp (qp_be h id) (by simpa [BE.v] using hp)
          rw [hpos] at this; exact this
      · cases hbe
    · simp [pistonT, BS.btype] at hp
  · exact gp_imp (h.1 q) hp

theorem blk_shiftV {v : Vec} {V' V : View} (h : ShV v V' V) (p : Pos) : V'.blk p = V.blk (p.unshift v) := by
  unfold View.blk; rw [h.1 p, h.2 p]

theorem noP_of_noPist {s : St} (hI : Inv s) (h : ∀ q, ¬ PistAt s q) : NoP s := by
  refine ⟨fun q => ?_, fun q b hb => ?_⟩
  · cases hw : pistonT (s.world q).btype
    · rfl
    · exfalso; apply h q
      have hnm : ∀ sk f, s.world q ≠ .moving sk f := by
        intro sk f e; rw [e] at hw; simp [pistonT, BS.btype] at hw
      refine ⟨?_, ?_⟩
      · unfold View.real; simp only [St.view]
        cases hwq : s.world q <;> simp_all [pistonT, BS.btype, realBS]
      · unfold View.blk; simp only [St.view]
        cases hwq : s.world q <;> simp_all [pistonT, BS.btype]
  · cases hm : pistonT b.moved.btype
    · rfl
    · exfalso; apply h q
      have hb' := hb
      unfold St.beAt at hb'
      split at hb'
      · rename_i id hid
        split at hb'
        · cases hb'
        · rename_i hl
          simp only [Option.some.injEq] at hb'; subst hb'
          have hmv := (hI.mapLive q id hid (by simpa using hl)).2.1
          have hw : ∃ sk f, s.world q = .moving sk f := by
            cases e : s.world q <;> simp_all [BS.isMoving]
          obtain ⟨sk, f, hw⟩ := hw
          have hreal : realBS (s.bes[id]!).moved = true := by
            cases e : (s.bes[id]!).moved <;> simp_all [pistonT, BS.btype, realBS]
          refine ⟨?_, ?_⟩
          · unfold View.real; simp only [St.view, hw, hb, Option.map_some]; simpa [BE.v] using hreal
          · unfold View.blk; simp only [St.view, hw, hb, Option.map_some]; simpa [BE.v] using hm
      · cases hb'

/-- A FLYING MACHINE NEEDS AT LEAST TWO PISTONS [P]: if all pistons of a valid machine (world and heap) are at a
    single position P0, it does not move. -/
theorem onePiston_static (P0 : Pos) (s : St) (T : Nat) (v : Vec) (hv : ValidFMI Inv3' s T v) (hq : QPo P0 s) :
    v.norm1 = 0 := by
  obtain ⟨hw, hT, hfin, hreal, s', hr, hobs⟩ := id hv
  by_cases hex : ∃ q, PistAt s q
  · obtain ⟨q, hqp⟩ := hex
    have hq0 := pist_at hw.1.1.toInv hq hqp
    have hsh := shv_of_obs hobs
    have hq' : QPo P0 s' := qp_reach T hq hr
    have hw' : WFI Inv3' s' := wfi_reach3 T hw (by
      -- ReachAx' is not needed: ReachNZT given
      exact hr)
    have hp' : PistAt s' (q.shift v) := by
      refine ⟨?_, ?_⟩
      · rw [real_shiftV hsh, unshift_shiftP]; exact hqp.1
      · rw [blk_shiftV hsh, unshift_shiftP]; exact hqp.2
    have := pist_at hw'.1.1.toInv hq' hp'
    rw [hq0] at this
    have hx := congrArg Pos.x this; have hy := congrArg Pos.y this; have hz := congrArg Pos.z this
    simp only [Pos.shift] at hx hy hz
    simp only [Myren.V3.norm1]; omega
  · exact noPiston_static s T v hv (noP_of_noPist hw.1.1.toInv (fun q hq => hex ⟨q, hq⟩))

end UM.Speed
#print axioms UM.Speed.onePiston_static
