/- UM.Speed.P2ExtFinal : the piston extension event, unconditionally. -/
import UM.Speed.P2Erase
import UM.Speed.P2ExtAsm

namespace UM.Speed

theorem extFact : ExtFact := extFact_of_parts qsSetBlock mbSplit

end UM.Speed
#print axioms UM.Speed.extFact
