import UM.Speed.Quiet
import UM.Speed.Spec
namespace UM.Speed
open UM

theorem blockTicksPhase_sq (n : Nat) : Sq0 (blockTicksPhase n) := by
  have ih := SQ.all n
  unfold blockTicksPhase
  sq0

theorem p1Spec : P1Spec := by
  intro n s _ _ _ _ _
  exact (blockTicksPhase_sq n).acct (s := s) trivial

#print axioms p1Spec
end UM.Speed
