/- UM.Speed.Strict3 : strict bound for Inv3 from the density theorem and the non-piston fact. -/
import UM.Speed.InvLow

namespace UM.Speed
open UM

theorem strict3_of (hD : DensityBound3) (hN : NonPistonK3) : StrictBound3 := by
  intro s T v hv hX
  obtain ⟨_, _, ⟨Ls, hLs⟩, ⟨p0, hp0⟩, _⟩ := id hv
  obtain ⟨L, hn, hc⟩ : ∃ L : List Pos, L.Nodup ∧ ∀ p, s.world p ≠ .air → p ∈ L :=
    ⟨dd Ls, nodup_dd Ls, fun p hp => (mem_dd).2 (hLs p hp)⟩
  have hC : 0 < cntK allT L s.view := by
    unfold cntK
    refine List.length_pos_of_mem (List.mem_filter.2 ⟨hc p0 (real_nonair _ _ hp0), ?_⟩)
    simp [View.realK, hp0, allT]
  have hP := power_arith v.norm1 _ _ T hC (hN s T v hv hX L ⟨hn, hc⟩) (hD s T v hv L hn hc)
  exact strict_arith _ _ _ hC (Nat.pos_of_ne_zero hX) hP

end UM.Speed
#print axioms UM.Speed.strict3_of
