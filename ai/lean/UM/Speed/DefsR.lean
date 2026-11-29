/-
  UM.Speed.DefsR : the SLIME-FREE AXIS bound.
    Theorem target `SlimeFreeBound`: a valid flying machine with no slime/honey whose moves are all along one axis,
    moving by v = k·d, with C real blocks in r rows (rows = lines parallel to d), satisfies
        |v|₁ (13 C + 11 r) ≤ 4 C T      (speed ≤ 4/(13 + 11 r/C) blocks/tick).
  Idea: the rear block of a row has nothing behind it, so it is moved only by a pull, and without slime a pull moves
  exactly one block (PullOne.lean).  The sum of the rear positions of all rows rises by r·|v| over the period, and
  only size-1 moves raise it, so ≥ r|v| moves carry a single block: S ≤ 12(P − Q) + Q with Q ≥ r|v|.
-/
import UM.Speed.P2KRet
import UM.Speed.PullOne

namespace UM.Speed
open UM

/-- every block the view shows (a moving cell: the block it carries) is neither slime nor honey. -/
def SlimeFreeS (s : St) : Prop := ∀ p, s.view.blk p ≠ .slime ∧ s.view.blk p ≠ .honey

/-- every block entity in the heap (live or dead) carries neither slime nor honey. -/
def SlimeFreeBE (s : St) : Prop :=
  ∀ id, id < s.bes.size → (s.bes[id]! : BE).moved ≠ .slime ∧ (s.bes[id]! : BE).moved ≠ .honey

/-- every block moved in the run a → b (non-source moving BE created) moves along the axis a. -/
def AxisStep (ax : Axis) (a b : St) : Prop :=
  ∀ id, a.bes.size ≤ id → ∀ h : id < b.bes.size, b.bes[id].source = false → b.bes[id].dir.axis = ax

/-- T ticks, no 0-tick, every tick axis-only, every state slime-free. -/
def ReachAx (ax : Axis) : Nat → St → St → Prop
  | 0, s, s' => s' = s
  | k+1, s, s' => ∃ m, StepNZT s m ∧ AxisStep ax s m ∧ SlimeFreeS m ∧ SlimeFreeBE m ∧ ReachAx ax k m s'

def dotD (d : Dir) (p : Pos) : Int := d.step.1 * p.x + d.step.2.1 * p.y + d.step.2.2 * p.z

/-- q lies on the line through p parallel to d. -/
def sameRow (d : Dir) (p q : Pos) : Prop := q = p.rel d (dotD d q - dotD d p)
instance (d : Dir) (p q : Pos) : Decidable (sameRow d p q) := by unfold sameRow; infer_instance

/-- p is the rear (smallest d-coordinate) real cell of its row, among the cells of L. -/
def rearIn (L : List Pos) (V : View) (d : Dir) (p : Pos) : Bool :=
  V.real p && L.all (fun q => !(V.real q && decide (sameRow d p q) && decide (dotD d q < dotD d p)))

def rearCnt (L : List Pos) (V : View) (d : Dir) : Nat := (L.filter (rearIn L V d)).length
def rearSum (L : List Pos) (V : View) (d : Dir) : Int := ((L.filter (rearIn L V d)).map (dotD d)).sum

/-- number of single-block moves of a move record. -/
def ones (M : List (List BS)) : Nat := (M.filter (fun m => m.length == 1)).length

/-- [P2R] block events in a slime-free axis tick: the density move record M also pays for every rear advance with a
    single-block move. -/
def P2R : Prop :=
  ∀ n s (d : Dir), Inv3' s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
    SlimeFreeS s → SlimeFreeBE s → AxisStep d.axis s (ph2 n s) →
    ∃ M, MovesOK M ∧ (∀ k, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length 0 s (ph2 n s)) ∧
      ∀ L, Cov L s (ph2 n s) → cnt L (ph2 n s).view = cnt L s.view →
        rearSum L (ph2 n s).view d ≤ rearSum L s.view d + ones M

/-- valid slime-free axis flying machine moving by v = k·d. -/
def ValidAx (s : St) (T : Nat) (v : Vec) (d : Dir) : Prop :=
  WFI Inv3' s ∧ 0 < T ∧ (∃ L : List Pos, ∀ p, s.world p ≠ .air → p ∈ L) ∧ (∃ p, s.view.real p = true) ∧
  SlimeFreeS s ∧ SlimeFreeBE s ∧ (∃ k : Nat, v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) ∧
  ∃ s', ReachAx d.axis T s s' ∧ Obs.Eq s'.obs (s.obs.shift v)

/-- MAIN TARGET (slime-free axis bound). -/
def SlimeFreeBound : Prop :=
  ∀ s T v d, ValidAx s T v d → ∀ L : List Pos, L.Nodup → (∀ p, s.world p ≠ .air → p ∈ L) →
    v.norm1 * (13 * cnt L s.view + 11 * rearCnt L s.view d) ≤ 4 * cnt L s.view * T

/-- glue target. -/
def SlimeFreeFrom : Prop := P2R → SlimeFreeBound

end UM.Speed
