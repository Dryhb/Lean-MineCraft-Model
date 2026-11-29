/-
  UM.ModelFacts8 : facts found while working on the speed bounds (kept so they need not be re-found).
-/
import UM.ModelFacts

namespace UM.Facts8
open UM UM.Facts

/-- piston at o facing east, slime in front, redstone block placed ON the slime (above-front of the piston). -/
def wQCS (k : Nat) : St := runW [(o, .piston false .east false), (P 1 0 0, .slime)] (do rb (P 1 1 0); bump F o) k

/-- CATERPILLAR FACT (C). A single redstone block can power a piston by quasi-connectivity (it is next to the cell
    above the piston) while sitting on the slime that piston pushes: the piston extends and drags its own power
    source along (redstone block (1,1,0) → (2,1,0), slime (1,0,0) → (2,0,0)); the block then no longer powers the
    piston, which retracts. So "a redstone block is never pushed by a piston it powers" is false with slime. -/
theorem f_qc_self_push :
    (wQCS 0).pistonSignal o .east = true ∧
    at' (wQCS 3) 2 1 0 = .redstoneBlock ∧ at' (wQCS 3) 2 0 0 = .slime ∧ at' (wQCS 3) 1 1 0 = .air ∧
    ok (wQCS 3) := by decide +kernel

end UM.Facts8
#print axioms UM.Facts8.f_qc_self_push
