import UM.Speed.InvLow3
import UM.Speed.InvLow4
import UM.Speed.InvLow5
import UM.Speed.InvLow6
import UM.Speed.InvLow9
import UM.Speed.InvLow7
import UM.Speed.InvLow8
namespace UM.Speed
open UM UM.Speed.X


theorem engL_succ (n : Nat) (ih : EngL n) : EngL (n+1) :=
  ⟨engL_succ_0 n ih, engL_succ_1 n ih, engL_succ_2 n ih, engL_succ_3 n ih, engL_succ_4 n ih, engL_succ_5 n ih, engL_succ_6 n ih, engL_succ_7 n ih, engL_succ_8 n ih, engL_succ_9 n ih, engL_succ_10 n ih, engL_succ_11 n ih, engL_succ_12 n ih, engL_succ_13 n ih, engL_succ_14 n ih, engL_succ_15 n ih, engL_succ_16 n ih, engL_succ_17 n ih, engL_succ_18 n ih, engL_succ_19 n ih⟩

theorem engL (n : Nat) : EngL n := by
  induction n with
  | zero => exact engL_zero
  | succ n ih => exact engL_succ n ih

end UM.Speed
