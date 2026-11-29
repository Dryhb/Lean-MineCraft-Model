import UM.Tick
open UM

def ch : BS → String
  | .air => "." | .sandstone => "S" | .glass => "G" | .terracotta _ => "T"
  | .redstoneBlock => "R" | .slime => "L" | .honey => "H"
  | .observer _ true => "O" | .observer _ false => "o"
  | .noteBlock .. => "N" | .lamp true => "*" | .lamp false => "l"
  | .piston false _ true => "P" | .piston false _ false => "p"
  | .piston true _ true => "Q" | .piston true _ false => "q"
  | .head false .. => "h" | .head true .. => "k" | .moving .. => "~"

/-- rows of x in [x0,x1] at y, for each z in zs separated by '/' -/
def render (s : St) (x0 x1 : Int) (y : Int) (zs : List Int) : String :=
  "/".intercalate (zs.map fun z => String.ofList ((List.range (x1 - x0 + 1).toNat).flatMap fun (i : Nat) =>
    (ch (s.get ⟨x0 + (i : Int), y, z⟩)).toList)) ++ (match s.oos with | some r => " OOS:" ++ r | none => "")

def run (s : St) (m : M Unit) : St := (m.run s).2
def runT (s : St) (n : Nat) : St := run s (runTicks 100000 n)

/-- per-tick trace of a row -/
def trace (s : St) (n : Nat) (x0 x1 y : Int) (z : Int := 0) : List String := Id.run do
  let mut s := s
  let mut out := [s!"t0  {render s x0 x1 y [z]}"]
  for i in [1:n+1] do
    s := runT s 1
    out := out ++ [s!"t{i}  {render s x0 x1 y [z]}"]
  return out

def pr (l : List String) : IO Unit := for x in l do IO.println x
def P (x y z : Int) : Pos := ⟨x, y, z⟩
def Y : Int := 64

-- 1. piston (0) facing east, sandstone at 1, redstone block poked at (0,y,1)(side)
def s1 : St := run (St.ofList [(P 0 Y 0, .piston false .east false), (P 1 Y 0, .sandstone)]) (poke 100000 (P 0 Y 1) .redstoneBlock)
#eval pr (trace s1 8 0 4 Y)

-- 2. push limit
def row (n : Nat) : St := run (St.ofList ((P 0 Y 0, .piston false .east false) :: (List.range n).map fun (i : Nat) => (P ((i:Int)+1) Y 0, BS.sandstone))) (poke 100000 (P 0 Y 1) .redstoneBlock)
#eval pr ["12:"] *> pr (trace (row 12) 5 0 14 Y) *> pr ["13:"] *> pr (trace (row 13) 5 0 15 Y)
#eval (row 12 |>.events.length, (row 13).events.length)

-- 3. sticky pull
def s3 : St := run (St.ofList [(P 0 Y 0, .piston true .east false), (P 1 Y 0, .sandstone)]) (poke 100000 (P 0 Y 1) .redstoneBlock)
def s3b : St := run (runT s3 6) (poke 100000 (P 0 Y 1) .air)
#eval pr (trace s3 6 0 4 Y) *> pr ["unpower:"] *> pr (trace s3b 8 0 4 Y)

-- 4. slime branch: piston x=0 facing east, slime at 1, sandstone at (1,y,1) & (1,y,-1)? use z: sandstone at z=1 of slime
def s4 : St := run (St.ofList [(P 0 Y 0, .piston false .east false), (P 1 Y 0, .slime), (P 1 Y 1, .sandstone), (P 1 Y (-1), .honey), (P 1 Y (-2), .sandstone)]) (poke 100000 (P 0 Y 1) .redstoneBlock)
-- note redstone block at (0,y,1) fine (not in the way)
#eval pr (trace s4 6 0 3 Y (z := 0)) *> pr (["z=-2..1 layers"]) *>
  pr [render (runT s4 6) 0 3 Y [-2,-1,0,1]]
-- 5. terracotta: pushed; not pulled; not dragged by slime
def s5 : St := run (St.ofList [(P 0 Y 0, .piston true .east false), (P 1 Y 0, .terracotta .east)]) (poke 100000 (P 0 Y 1) .redstoneBlock)
def s5b : St := run (runT s5 6) (poke 100000 (P 0 Y 1) .air)
#eval pr [render (runT s5 6) 0 4 Y [0], render (runT s5b 10) 0 4 Y [0]]
def s5c : St := run (St.ofList [(P 0 Y 0, .piston false .east false), (P 1 Y 0, .slime), (P 1 Y 1, .terracotta .east), (P 1 Y (-1), .sandstone)]) (poke 100000 (P 0 Y (-1)) .redstoneBlock)
#eval render (runT s5c 6) 0 3 Y [-1,0,1]
-- slime pushed north by piston facing north; terracotta on its east side, sandstone on west
def s5e : St := run (St.ofList [(P 0 Y 3, .piston false .north false), (P 0 Y 2, .slime), (P 1 Y 2, .terracotta .east), (P (-1) Y 2, .sandstone)]) (poke 100000 (P 1 Y 3) .redstoneBlock)
#eval render (runT s5e 6) (-1) 2 Y [0,1,2,3]
-- terracotta facing north sideways (should it be pushed at all? pushable only along facing=conn dir)
def s5d : St := run (St.ofList [(P 0 Y 0, .piston false .east false), (P 1 Y 0, .terracotta .north)]) (poke 100000 (P 0 Y 1) .redstoneBlock)
#eval render (runT s5d 6) 0 3 Y [0]

-- 6a. observer clock: A faces east (watches x=1), then B placed at 1 facing west (watches x=0)
def s6 : St := run (St.ofList [(P 0 Y 0, .observer .east false)]) (poke 100000 (P 1 Y 0) (.observer .west false))
#eval pr (trace s6 12 0 1 Y)
-- 6b. observer detecting a lamp turning on. obs at 0 facing east watches lamp A at 1; output lamp B at -1; trigger R poked at 2
def s6e : St := run (St.ofList [(P 0 Y 0, .observer .east false), (P 1 Y 0, .lamp false), (P (-1) Y 0, .lamp false)]) (poke 100000 (P 2 Y 0) .redstoneBlock)
#eval pr (trace s6e 10 (-1) 2 Y)
-- 6c lamp
def s6c : St := run (St.ofList [(P 0 Y 0, .lamp false)]) (poke 100000 (P 1 Y 0) .redstoneBlock)
def s6d : St := run (runT s6c 2) (poke 100000 (P 1 Y 0) .air)
#eval pr (trace s6c 2 0 1 Y) *> pr ["off:"] *> pr (trace s6d 6 0 1 Y)

-- 8. quasi-connectivity: piston at (0,Y,0) facing east, redstone block at (0,Y+1,1)? needs diagonal above: (1,Y+1,0) is above-neighbour-adjacent; use (0,Y+1,1) (diagonal up)
def s8 : St := run (St.ofList [(P 0 Y 0, .piston false .east false), (P 1 Y 0, .sandstone)]) (poke 100000 (P 0 (Y+1) 1) .redstoneBlock)
#eval pr (trace s8 5 0 3 Y)
-- control: redstone block 2 above (0,Y+2,0): no
def s8c : St := run (St.ofList [(P 0 Y 0, .piston false .east false), (P 1 Y 0, .sandstone)]) (poke 100000 (P 0 (Y+2) 0) .redstoneBlock)
#eval pr (trace s8c 5 0 3 Y)
-- directly above piston (0,Y+1,0)
def s8d : St := run (St.ofList [(P 0 Y 0, .piston false .east false), (P 1 Y 0, .sandstone)]) (poke 100000 (P 0 (Y+1) 0) .redstoneBlock)
#eval pr (trace s8d 5 0 3 Y)
-- 8b. diagonal block powers only after a later neighbour update of the piston (BUD): place sandstone at (0,Y,-1)
def s8e : St := run (runT s8 3) (poke 100000 (P 0 Y (-1)) .sandstone)
#eval pr (trace s8e 5 0 3 Y)

-- 7. Flying-machine attempt. Brute-force searches (scratch, not kept) over 1x6 and 2x4 layouts of <=6 blocks
--    (sticky pistons E/W, slime, observers E/W/N/S) found no sustained mover. Here: the building block,
--    an observer pulse driving a sticky piston that pulls a slime block back: obs(-1) faces west, piston(0) faces east, slime(1).
--    Trigger: place sandstone at -2 (observer sees it).
def s7 : St := run (St.ofList [(P (-1) Y 0, .observer .west false), (P 0 Y 0, .piston true .east false), (P 1 Y 0, .slime)]) (poke 100000 (P (-2) Y 0) .sandstone)
#eval pr (trace s7 24 (-2) 4 Y)

-- 7b. user layout: z=0: obs(east) slime1 sticky(west) ; z=1: sticky(east) slime2 obs(west)
def l7 : List (Pos × BS) := [(P 0 Y 0, .observer .east false), (P 1 Y 0, .slime), (P 2 Y 0, .piston true .west false),
  (P 1 Y 1, .piston true .east false), (P 2 Y 1, .slime)]
def s7b : St := run (St.ofList l7) (poke 100000 (P 3 Y 1) (.observer .west false))
def s7c : St := run (St.ofList (l7 ++ [(P 3 Y 1, .observer .west false)])) (poke 100000 (P (-1) Y 0) .sandstone)
def tr2 (s : St) (n : Nat) : List String := Id.run do
  let mut s := s
  let mut out := [s!"t0 {render s (-1) 8 Y [0,1]}"]
  for i in [1:n+1] do
    s := runT s 1
    out := out ++ [s!"t{i} {render s (-1) 8 Y [0,1]}"]
  return out
#eval pr (tr2 s7b 16)
#eval pr (tr2 s7c 16)

-- 7c. all 4 observer orientation combos of the user layout; trigger = place the second observer last, then also redstone poke next to slime
def l7c (a b : Dir) (first : Bool) : St :=
  let base := [(P 1 Y 0, BS.slime), (P 2 Y 0, .piston true .west false), (P 1 Y 1, .piston true .east false), (P 2 Y 1, .slime)]
  let oa := (P 0 Y 0, BS.observer a false); let ob := (P 3 Y 1, BS.observer b false)
  if first then run (St.ofList (base ++ [oa])) (poke 100000 ob.1 ob.2) else run (St.ofList (base ++ [ob])) (poke 100000 oa.1 oa.2)
#eval do
  for a in [Dir.east, .west] do for b in [Dir.east, .west] do for f in [true, false] do
    let s := runT (l7c a b f) 30
    IO.println s!"{repr a} {repr b} first={f}: {render s (-1) 8 Y [0,1]}"
