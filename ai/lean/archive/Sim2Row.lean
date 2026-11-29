import UM.TestMain
import UM.ModelFacts
open UM UM.Facts

-- row A (z = 0): P piston facing east at x = 0, Q sticky piston facing west at x = 2.
-- side row (z = 1): redstone blocks placed / removed as external power (not part of the machine).
def w0 : List (Pos × BS) := [(o, .piston false .east false), (P 2 0 0, .piston true .west false)]

def show1 (tag : String) (s : St) : IO Unit := do
  let cells := (List.range 7).flatMap fun (i : Nat) => [P ((i : Int) - 1) 0 0, P ((i : Int) - 1) 0 1]
  let l := cells.filterMap fun p => let b := s.get p; if b.isAir then none else some s!"({p.x},{p.z}) {bsStr b}"
  IO.println s!"{tag} oos={s.oos.isSome} zeroTicks={zeroTicks s}: {l}"

#eval do
  let run (pre : M Unit) (k : Nat) := runW w0 pre k
  show1 "start" (run (pure ()) 0)
  -- 1. power Q from the side, Q extends (head at x = 1)
  show1 "Q powered +3t" (run (rb (P 2 0 1)) 3)
  -- 2. unpower Q: Q retracts and pulls P from x = 0 to x = 1
  show1 "Q unpowered +3t" (run (do rb (P 2 0 1); runTicks F 3; air (P 2 0 1)) 3)
  -- 3. power P from the side at its new place: P extends, pushes Q from x = 2 to x = 3
  show1 "P powered +3t" (run (do rb (P 2 0 1); runTicks F 3; air (P 2 0 1); runTicks F 3; rb (P 1 0 1)) 3)
  -- 4. unpower P: P retracts (normal piston, head removed)
  show1 "P unpowered +3t" (run (do rb (P 2 0 1); runTicks F 3; air (P 2 0 1); runTicks F 3; rb (P 1 0 1); runTicks F 3; air (P 1 0 1)) 3)
