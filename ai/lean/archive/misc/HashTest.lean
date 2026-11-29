/- Hash-order test: same contraption at two absolute origins gives different end states (research/hashtest/SETUP.md).
   Not imported by UM.lean. -/
import UM.Tick
open UM

/-- origin = min corner. Relative layout (x east, z south): see research/hashtest/SETUP.md -/
def hbuild (o : Pos) : St :=
  let q (x y z : Int) : Pos := ⟨o.x + x, o.y + y, o.z + z⟩
  St.ofList [
    (q 1 0 1, .piston false .east false),
    (q 2 0 1, .slime), (q 2 0 0, .sandstone), (q 2 0 2, .sandstone),
    (q 1 0 2, .observer .east false), (q 1 0 0, .observer .east false),
    (q 0 0 2, .piston false .north false), (q 0 0 0, .piston false .south false),
    (q 0 0 1, .sandstone)]

def hrun (o : Pos) (n : Nat) : St :=
  let s := ((poke 100000 ⟨o.x + 1, o.y + 1, o.z + 1⟩ .redstoneBlock : M Unit).run (hbuild o)).2
  ((runTicks 100000 n : M Unit).run s).2

/-- non-air blocks in the box x -1..5, y 0..2, z -2..4 relative to the origin, printed relative to it -/
def hdump (o : Pos) (n : Nat) : List String :=
  let w := hrun o n
  (List.range 7).flatMap fun (x : Nat) => (List.range 3).flatMap fun (y : Nat) => (List.range 7).filterMap fun (z : Nat) =>
    let xi : Int := (x:Int) - 1
    let yi : Int := (y:Int)
    let zi : Int := (z:Int) - 2
    let b := w.get ⟨o.x + xi, o.y + yi, o.z + zi⟩
    if b.isAir then none else some s!"{xi} {yi} {zi} {repr b}"

def o1 : Pos := ⟨0, 64, 0⟩
def o2 : Pos := ⟨12, 64, 0⟩
#eval [bucket 16 ⟨2,64,2⟩, bucket 16 ⟨2,64,0⟩, bucket 16 ⟨14,64,2⟩, bucket 16 ⟨14,64,0⟩]
#eval (hdump o1 20, hdump o2 20, hdump o1 20 == hdump o2 20, (hrun o1 20).oos, (hrun o2 20).oos)
#eval (hdump o1 20 == hdump o1 40, hdump o2 20 == hdump o2 40)  -- stable
#eval [hdump o1 4, hdump o2 4]
#eval do
  for l in hdump o1 20 do IO.println s!"o1 {l}"
  for l in hdump o2 20 do IO.println s!"o2 {l}"
