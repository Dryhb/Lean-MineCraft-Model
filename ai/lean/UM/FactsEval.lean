import UM.Tick
namespace UM.Facts
def F : Nat := 64
def P (x y z : Int) : Pos := ⟨x,y,z⟩
def runW (l : List (Pos × BS)) (pre : M Unit) (k : Nat) : St :=
  ((do pre; runTicks F k).run (St.ofList l)).2
def show1 (b : BS) : String := match b with
  | .air => "." | .sandstone => "S" | .glass => "G" | .redstoneBlock => "R" | .slime => "L" | .honey => "H"
  | .piston s _ e => (if s then "Y" else "P") ++ (if e then "+" else "")
  | .head _ _ _ => "h" | .moving _ _ => "m" | .observer _ p => if p then "O*" else "O"
  | .lamp l => if l then "l*" else "l" | .noteBlock _ _ p => if p then "n*" else "n"
  | .trapdoor _ _ o _ => if o then "T/" else "T" | .terracotta _ => "C"
def tr (l : List (Pos × BS)) (pre : M Unit) (k : Nat) (ps : List Pos) : IO Unit := do
  for t in List.range (k+1) do
    let s := runW l pre t
    IO.println s!"t={t} {ps.map (fun p => show1 (s.world p))} ev={s.events.length} oos={s.oos}"
