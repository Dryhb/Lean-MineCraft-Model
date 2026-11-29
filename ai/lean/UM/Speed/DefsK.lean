/-
  UM.Speed.DefsK : the class-restricted accounting, for the DENSITY bound (Myren-model `density_bound`):
      |v|₁ (C + 12 n) ≤ 4 n T     (n = number of pistons, C = number of real blocks),
  i.e. speed ≤ 80d/(12d+1) b/s with d = n/C.  One period, same validity/period hypotheses as speed_bound.

  Idea: the core proof's per-phase accounting holds for the real blocks of ANY block class k (a predicate on
  block types): moves and landings keep the block type, cascades only change observers/lamps/note blocks
  in place or destroy heads/bases, a retracting base becomes a moving cell carrying the same piston type.
  The pushes of a block-event phase are recorded once as a list M of moves (block states pushed by each
  non-empty move), and the accounting holds for every k with S_k = pushed blocks of class k, P = |M|.
  With k = all: C|v| ≤ S, S ≤ 12P.  With k = pistons (every pusher is a piston): n|v| ≤ S_p, 3(S_p+P) ≤ nT.
-/
import UM.Speed.Final

namespace UM.Speed
open UM

/-- the block a cell stands for (a moving cell: the block its live BE carries). -/
def View.blk (V : View) (p : Pos) : BS :=
  match V.world p with
  | .moving .. => match V.be p with
    | some b => b.moved
    | none => .air
  | st => st

/-- real cell whose block type is in the class k. -/
def View.realK (k : BType → Bool) (V : View) (p : Pos) : Bool := V.real p && k (V.blk p).btype

def cntK (k : BType → Bool) (L : List Pos) (V : View) : Nat := (L.filter (V.realK k)).length
def phiK (k : BType → Bool) (L : List Pos) (u : Vec) (V : View) : Int := ((L.filter (V.realK k)).map (dot u)).sum
def potK (k : BType → Bool) (L : List Pos) (V : View) : Nat := ((L.filter (V.realK k)).map V.w).sum

/-- Acct restricted to the class k (Acct = AcctK (fun _ => true), see `acctK_all`). -/
def AcctK (k : BType → Bool) (S P K : Nat) (a b : St) : Prop :=
  ∀ (u : Vec) (L : List Pos), u.unit → Cov L a b →
    cntK k L b.view ≤ cntK k L a.view ∧
    (cntK k L b.view = cntK k L a.view →
      phiK k L u b.view ≤ phiK k L u a.view + S ∧
      3 * (S + P) + potK k L a.view ≤ potK k L b.view + K * cntK k L a.view)

/-- pushed blocks of class k in a list of moves. -/
def sumK (k : BType → Bool) (M : List (List BS)) : Nat := (M.map (fun m => (m.filter (fun x => k x.btype)).length)).sum

/-- a valid record of the non-empty moves of a phase. -/
def MovesOK (M : List (List BS)) : Prop := ∀ m ∈ M, m ≠ [] ∧ m.length ≤ 12

/-! ## Phase interfaces (same hypotheses as the core proof, invariant Inv'') -/

def P1K : Prop :=
  ∀ n s, Inv'' s → s.handling = true → s.oos = none → (ph1 n s).oos = none → NZ s (ph1 n s) →
    ∀ k, AcctK k 0 0 0 s (ph1 n s)

/-- block events: one move record M serves every class k containing the pistons (the pusher of every
    move is a piston, so it gains its 3 only in such classes). -/
def P2K : Prop :=
  ∀ n s, Inv'' s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
    ∃ M, MovesOK M ∧ ∀ k, k .piston = true → k .stickyPiston = true →
      AcctK k (sumK k M) M.length 0 s (ph2 n s)

def P3K : Prop :=
  ∀ n s, Inv'' s → s.handling = false → s.oos = none → (ph3 n s).oos = none → NZ s (ph3 n s) →
    ∀ k, AcctK k 0 0 1 s (ph3 n s)

/-! ## The density theorem -/

def pistonT (t : BType) : Bool := t == .piston || t == .stickyPiston
def allT (_ : BType) : Bool := true

/-- MAIN TARGET (density): |v|₁ (C + 12 n) ≤ 4 n T, i.e. speed ≤ 80d/(12d+1) b/s. -/
def DensityBound : Prop :=
  ∀ s T v, ValidFMI Inv'' s T v → ∀ L : List Pos, L.Nodup → (∀ p, s.world p ≠ .air → p ∈ L) →
    v.norm1 * (cntK allT L s.view + 12 * cntK pistonT L s.view) ≤ 4 * cntK pistonT L s.view * T

end UM.Speed
