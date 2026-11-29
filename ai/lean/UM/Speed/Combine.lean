/-
  UM.Speed.Combine : the piston-free-row bound combined with the counting of several piston-free rows.
  `pistonFreeRows_combined` [P]: in an axis-only valid machine (slime allowed) with at least one row R holding a
  real block and no piston, and D a duplicate-free list of real non-piston cells of the start state (e.g. one block
  from each of u piston-free rows), m ≥ max 2 |D|, so |v|₁ (13 C − 12 M) ≤ 4 (C − M) T with M = max 2 |D|.
  (The front block of the frontmost pusher would add one more, but only once lifted to the start state: [H].)
-/
import UM.Speed.Lift2Ph2

namespace UM.Speed
open UM

theorem pistonFreeRows_combined (r0 : Pos) (d : Dir) (s : St) (T : Nat) (k : Int)
    (hv : ValidFMI Inv3' s T ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (hk : k ≠ 0)
    (s' : St) (hr : UM.Facts3.ReachAx' d.axis T s s')
    (hobs : Obs.Eq s'.obs (s.obs.shift ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩))
    (L : List Pos) (hLn : L.Nodup) (hcs : ∀ p, s.world p ≠ .air → p ∈ L) (hc : Cov L s s')
    (q0 : Pos) (hq0 : InRow r0 d q0) (hreal : s.view.real q0 = true) (hnp : NoPisR r0 d s)
    (D : List Pos) (hD : D.Nodup) (hDL : ∀ x ∈ D, x ∈ L)
    (hDnp : ∀ x ∈ D, s.view.real x = true ∧ pistonT (s.view.blk x).btype = false) :
    (⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩ : Vec).norm1 *
        (13 * cntK allT L s.view - 12 * max 2 D.length) ≤ 4 * (cntK allT L s.view - max 2 D.length) * T := by
  by_cases h2 : D.length ≤ 2
  · rw [show max 2 D.length = 2 by omega]
    exact pistonFreeRow_final r0 d s T k hv hk s' hr hobs L hLn hcs hc q0 hq0 hreal hnp
  · rw [show max 2 D.length = D.length by omega]
    -- the D cells are distinct real non-pistons of s itself (tick boundary 0 of the period)
    have hr0 : ReachNZT T s s' := reachAx'_nzt d.axis T hr
    have hm := many_lift s s s' 0 T _ hv.1 rfl (by simpa using hr0) hobs L hc D hD hDL hDnp
    exact densityBound_m s T _ hv L hLn hcs D.length hm

end UM.Speed
#print axioms UM.Speed.pistonFreeRows_combined
