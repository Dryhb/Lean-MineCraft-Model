/- UM.Speed.P2Final : both piston events, unconditionally; the phase modulo per-event Inv. -/
import UM.Speed.P2Ret
import UM.Speed.P2ExtFinal

namespace UM.Speed

theorem retFact : RetFact := Ret.retFrom' (fun n p dir sticky ext t h1 h2 => mbSplit' n p dir sticky ext t h1 h2) mbCoreAV' avComp

theorem p2Spec_of_evInv (hI : EvInv) : P2Spec := p2Spec_of_branches extFact retFact hI

end UM.Speed
#print axioms UM.Speed.retFact
#print axioms UM.Speed.p2Spec_of_evInv
