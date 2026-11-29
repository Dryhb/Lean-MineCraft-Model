import UM.Speed.InvPresMv2C
import UM.Speed.InvPresMv2D1
import UM.Speed.InvPresMv2D2
import UM.Speed.InvPresMv2D3
import UM.Speed.InvPresMv2D4
import UM.Speed.InvPresMv2D4a
import UM.Speed.InvPresMv2D4b
namespace UM.Speed
open UM UM.Speed.X


theorem engM_succ (n : Nat) (ih : EngM n) : EngM (n+1) :=
  ⟨engM_succ_0 n ih, engM_succ_1 n ih, engM_succ_2 n ih, engM_succ_3 n ih, engM_succ_4 n ih, engM_succ_5 n ih, engM_succ_6 n ih, engM_succ_7 n ih, engM_succ_8 n ih, engM_succ_9 n ih, engM_succ_10 n ih, engM_succ_11 n ih, engM_succ_12 n ih, engM_succ_13 n ih, engM_succ_14 n ih, engM_succ_15 n ih, engM_succ_16 n ih, engM_succ_17 n ih, engM_succ_18 n ih, engM_succ_19 n ih⟩

theorem engM (n : Nat) : EngM n := by
  induction n with
  | zero => exact engM_zero
  | succ n ih => exact engM_succ n ih

end UM.Speed
