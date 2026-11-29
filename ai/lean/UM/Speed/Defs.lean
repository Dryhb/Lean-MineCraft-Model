/-
  UM.Speed.Defs : the speed theorem (fresh attempt, 2026-11-26), stated on the full engine model.

  THEOREM (Myren, push limit 12, no 0-tick):  a valid non-empty flying machine with period T game ticks
  and displacement v satisfies 13·|v|₁ ≤ 4·T, i.e. speed ≤ 4/13 blocks/gt = 12/13 · 20/3 = 80/13 b/s.

  Proof idea (identity-free form of myren_proof.txt, one period, no limit k → ∞):
   * real blocks: non-air cells that are not piston heads; a moving_piston cell counts as the block its
     block entity carries.  C = number of real blocks, Φ_u = Σ u·p over real cells (u = sign vector of v).
   * weight w ∈ {0..3} of a real cell = event phases it is still committed to: a moving cell with BE progress
     k has w = 3 - k; an extended piston whose pushed block sits at p+2f (moving, extending, dir f, non-source)
     inherits that block's weight (it is the pusher of that push).  D = Σ w.
   * per tick: block ticks change nothing (Acct 0 0 0); block events push S blocks with P non-empty moves,
     S ≤ 12 P, raise D by ≥ 3(S+P) and Φ_u by ≤ S (Acct S P 0); block entities lower each weight by ≤ 1
     (Acct 0 0 1).  C never increases.
   * over the period C, Φ_u (up to C·|v|₁) and D are fixed by the observable-state equality, so
     C·|v|₁ ≤ S and 3(S+P) ≤ C·T; with S ≤ 12P and C > 0 this is 13|v|₁ ≤ 4T.
-/
import UM.Flying

namespace UM.Speed
open UM

/-! ## A view of the state: the world and the live block entity at each cell -/

/-- The fields of a moving-piston block entity that matter for the accounting. -/
structure BEV where
  moved : BS
  progress : Nat
  extending : Bool
  dir : Dir
  source : Bool
  deriving DecidableEq, Repr

structure View where
  world : Pos → BS
  be : Pos → Option BEV

def _root_.UM.BE.v (b : BE) : BEV := ⟨b.moved, b.progress, b.extending, b.dir, b.source⟩
def _root_.UM.ObsBE.v (b : ObsBE) : BEV := ⟨b.moved, b.progress, b.extending, b.dir, b.source⟩

/-- The live block entity stored at p (= what `getBE` returns, without its lazy clean-up). -/
def _root_.UM.St.beAt (s : St) (p : Pos) : Option BE :=
  match s.beMap p with
  | some id => if s.bes[id]!.removed then none else some s.bes[id]!
  | none => none

def _root_.UM.St.view (s : St) : View := ⟨s.world, fun p => (s.beAt p).map BE.v⟩
def _root_.UM.Obs.view (o : Obs) : View := ⟨o.world, fun p => (o.beAt p).map ObsBE.v⟩

def _root_.UM.BS.isMoving : BS → Bool
  | .moving .. => true
  | _ => false

/-- A block of the machine (piston heads and moving shells are not blocks by themselves). -/
def realBS : BS → Bool
  | .air | .head .. | .moving .. => false
  | _ => true

def View.real (V : View) (p : Pos) : Bool :=
  match V.world p with
  | .moving .. => match V.be p with
    | some b => realBS b.moved
    | none => false
  | st => realBS st

/-- Remaining committed event phases of a moving block entity. -/
def rem (b : BEV) : Nat := 3 - b.progress

def View.w (V : View) (p : Pos) : Nat :=
  match V.world p with
  | .moving .. => match V.be p with
    | some b => rem b
    | none => 0
  | .piston _ f true =>
    match V.world (p.rel f 2), V.be (p.rel f 2) with
    | .moving .., some b => if b.extending && b.dir == f && !b.source && realBS b.moved then rem b else 0
    | _, _ => 0
  | _ => 0

/-! ## Counting over a cover list -/

def dot (u : Vec) (p : Pos) : Int := u.x * p.x + u.y * p.y + u.z * p.z

/-- A sign vector: every coordinate in {-1, 0, 1}. -/
def _root_.UM.Myren.V3.unit (u : Vec) : Prop := u.x.natAbs ≤ 1 ∧ u.y.natAbs ≤ 1 ∧ u.z.natAbs ≤ 1

def cnt (L : List Pos) (V : View) : Nat := (L.filter V.real).length
def phi (L : List Pos) (u : Vec) (V : View) : Int := ((L.filter V.real).map (dot u)).sum
def pot (L : List Pos) (V : View) : Nat := ((L.filter V.real).map V.w).sum

/-! ## Frames: what a run between two states may have changed -/

/-- The ghost log only grows (newest first). -/
def Ext (a b : St) : Prop := ∃ new, b.log = new ++ a.log

/-- p was written (writeCell) between a and b. -/
def Touched (a b : St) (p : Pos) : Prop :=
  ∃ new, b.log = new ++ a.log ∧ ∃ o n site, Change.write p o n site ∈ new

/-- Log grows, only logged cells change, the out-of-scope flag is never cleared. -/
def Frame (a b : St) : Prop :=
  Ext a b ∧ (∀ p, b.world p ≠ a.world p → Touched a b p) ∧ (a.oos.isSome → b.oos.isSome)

/-- L is a duplicate-free list containing every non-air cell of a and every cell written up to b. -/
def Cov (L : List Pos) (a b : St) : Prop :=
  L.Nodup ∧ (∀ p, a.world p ≠ .air → p ∈ L) ∧ (∀ p, Touched a b p → p ∈ L)

/-- No 0-tick placement logged between a and b. -/
def NZ (a b : St) : Prop := zeroTicks b = zeroTicks a

/-- The accounting relation: S pushed blocks, P non-empty moves, K units of consumption per real block.
    C never increases; if it is unchanged, Φ_u rises by ≤ S and D rises by ≥ 3(S+P) - K·C. -/
def Acct (S P K : Nat) (a b : St) : Prop :=
  ∀ (u : Vec) (L : List Pos), u.unit → Cov L a b →
    cnt L b.view ≤ cnt L a.view ∧
    (cnt L b.view = cnt L a.view →
      phi L u b.view ≤ phi L u a.view + S ∧
      3 * (S + P) + pot L a.view ≤ pot L b.view + K * cnt L a.view)

/-! ## Validity: the structural invariant of states between ticks / phases -/

structure Inv (s : St) : Prop where
  upIdle : s.upStack = [] ∧ s.upAdded = [] ∧ s.upCount = 0
  notTicking : s.tickingBE = false
  noPending : s.pendingT = []
  mapSize : ∀ p id, s.beMap p = some id → id < s.bes.size
  mapLive : ∀ p id, s.beMap p = some id → s.bes[id]!.removed = false →
    s.bes[id]!.pos = p ∧ (s.world p).isMoving = true ∧ s.bes[id]!.progress ≤ 2 ∧
    s.bes[id]!.progressO ≤ s.bes[id]!.progress
  liveMapped : ∀ id, id < s.bes.size → s.bes[id]!.removed = false → s.bes[id]!.hasLevel = true →
    s.beMap s.bes[id]!.pos = some id
  tickOnce : s.tickers.Nodup ∧ ∀ w₁ ∈ s.tickers, ∀ w₂ ∈ s.tickers, ∀ id,
    s.wr[w₁]! = some id → s.wr[w₂]! = some id → s.bes[id]!.removed = false → w₁ = w₂
  /-- no block entity carries a moving_piston (new BEs carry a pushed block, a head or a piston). -/
  movedOK : ∀ id, id < s.bes.size → (s.bes[id]!.moved).isMoving = false

/-- A valid state between game ticks. -/
def WF (s : St) : Prop := Inv s ∧ s.handling = false

/-! ## The theorem -/

/-- A valid, finite, non-empty flying machine with period T and displacement v, no 0-tick in its period. -/
def ValidFM (s : St) (T : Nat) (v : Vec) : Prop :=
  WF s ∧ 0 < T ∧ (∃ L : List Pos, ∀ p, s.world p ≠ .air → p ∈ L) ∧ (∃ p, s.view.real p = true) ∧
  ∃ s', ReachNZT T s s' ∧ Obs.Eq s'.obs (s.obs.shift v)

/-- MAIN TARGET: speed ≤ 4/13 blocks per game tick = 80/13 blocks per second. -/
def SpeedBound : Prop := ∀ s T v, ValidFM s T v → 13 * v.norm1 ≤ 4 * T

end UM.Speed
