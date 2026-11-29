import UM.Speed.InvHas3
import UM.Speed.InvHas4
import UM.Speed.InvHas5
import UM.Speed.InvHas6
import UM.Speed.InvHas9
import UM.Speed.InvHas7
import UM.Speed.InvHas8
namespace UM.Speed
open UM UM.Speed.X


theorem engH_succ (n : Nat) (ih : EngH n) : EngH (n+1) :=
  ⟨engH_succ_0 n ih, engH_succ_1 n ih, engH_succ_2 n ih, engH_succ_3 n ih, engH_succ_4 n ih, engH_succ_5 n ih, engH_succ_6 n ih, engH_succ_7 n ih, engH_succ_8 n ih, engH_succ_9 n ih, engH_succ_10 n ih, engH_succ_11 n ih, engH_succ_12 n ih, engH_succ_13 n ih, engH_succ_14 n ih, engH_succ_15 n ih, engH_succ_16 n ih, engH_succ_17 n ih, engH_succ_18 n ih, engH_succ_19 n ih⟩

theorem engH (n : Nat) : EngH n := by
  induction n with
  | zero => exact engH_zero
  | succ n ih => exact engH_succ n ih

end UM.Speed
