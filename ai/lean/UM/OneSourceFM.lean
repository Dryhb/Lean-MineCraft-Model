/-
  UM.OneSourceFM : a flying machine whose ONLY power source is ONE redstone block (no observer), found by the
  search research/search3p1rs (umsearch3). It moves UP 1 block every 9 game ticks, with no 0-tick placement.
  So "no fm whose only source is one redstone block" is FALSE (vertical machine; no horizontal one was found in the
  searched boxes).
-/
import UM.ModelFacts

namespace UM.OneSource
open UM UM.Facts

/-- sticky piston (0,2,0) facing down, piston (1,0,0) facing up, sticky piston (2,0,0) facing down, slime (0,1,0)
    and (1,1,0); the redstone block is placed at (1,2,0) as the trigger. -/
def w1 : List (Pos × BS) :=
  [(P 0 2 0, .piston true .down false), (P 1 0 0, .piston false .up false), (P 2 0 0, .piston true .down false),
   (P 0 1 0, .slime), (P 1 1 0, .slime)]
def wOS (k : Nat) : St := runW w1 (rb (P 1 2 0)) k

/-- ONE-REDSTONE-BLOCK FM (C): the state after tick 13 is the state after tick 4 shifted up by 1, and so is the state
    after tick 22 (two periods of 9), on the box x 0..2, y 0..5, z 0; no 0-tick; in scope. -/
theorem f_one_rs_fm :
    boxShift (wOS 4) (wOS 13) (P 0 1 0) (rng 0 2) (rng (-1) 4) (rng 0 0) ∧
    boxShift (wOS 13) (wOS 22) (P 0 1 0) (rng 0 2) (rng 0 5) (rng 0 0) ∧
    zeroTicks (wOS 22) = 0 ∧ ok (wOS 22) := by decide +kernel

end UM.OneSource
#print axioms UM.OneSource.f_one_rs_fm
