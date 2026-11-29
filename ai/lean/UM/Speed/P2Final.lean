import UM.Speed.P2Erase
import UM.Speed.P2ExtAsm
import UM.Speed.P2Ret

/-! ## (from P2ExtFinal) -/
/- UM.Speed.P2ExtFinal : the piston extension event, unconditionally. -/

namespace UM.Speed

theorem extFact : ExtFact := extFact_of_parts qsSetBlock mbSplit

end UM.Speed

/-! ## (from P2Final) -/
/- UM.Speed.P2Final : both piston events, unconditionally; the phase modulo per-event Inv. -/

namespace UM.Speed

theorem retFact : RetFact := Ret.retFrom' (fun n p dir sticky ext t h1 h2 => mbSplit' n p dir sticky ext t h1 h2) mbCoreAV' avComp

end UM.Speed
