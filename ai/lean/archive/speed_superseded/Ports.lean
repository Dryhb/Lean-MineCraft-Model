/-
  UM.Speed.Ports : statements (no proofs yet) of the Myren-model refinements on the engine model.
  Counts are over any duplicate-free cover L of the non-air cells of the start state.
-/
import UM.Speed.Final

namespace UM.Speed
open UM

/-- a real cell whose block is a piston or sticky piston (a moving cell counts as the block it carries). -/
def isPistonBS : BS → Bool
  | .piston .. => true
  | _ => false

def View.pist (V : View) (p : Pos) : Bool :=
  V.real p && match V.world p with
    | .moving .. => match V.be p with
      | some b => isPistonBS b.moved
      | none => false
    | st => isPistonBS st

def nPist (L : List Pos) (V : View) : Nat := (L.filter V.pist).length

def CoversS (L : List Pos) (s : St) : Prop := L.Nodup ∧ ∀ p, s.world p ≠ .air → p ∈ L

/-- [Density] Myren-model `density_bound`: |v|₁ (C + 12 n) ≤ 4 n T, i.e. speed ≤ 80d/(12d+1) b/s, d = n/C. -/
def DensityBoundMC : Prop :=
  ∀ s T v, ValidFMI Inv'' s T v → ∀ L, CoversS L s →
    v.norm1 * (cnt L s.view + 12 * nPist L s.view) ≤ 4 * nPist L s.view * T

/-- [Power source] a moving flying machine contains a non-piston real block (signal sources are observers
    and redstone blocks; without them no piston can extend, so nothing moves). -/
def NonPistonMC : Prop :=
  ∀ s T v, ValidFMI Inv'' s T v → v.norm1 ≠ 0 → ∀ L, CoversS L s → nPist L s.view < cnt L s.view

/-- [Power bound] Myren-model `power_bound`: |v|₁ (13C - 12) ≤ 4 (C - 1) T. -/
def PowerBoundMC : Prop :=
  ∀ s T v, ValidFMI Inv'' s T v → ∀ L, CoversS L s →
    v.norm1 * (13 * cnt L s.view - 12) ≤ 4 * (cnt L s.view - 1) * T

/-- [Strict] Myren-model `strict_bound`: every flying machine is strictly slower than 80/13 b/s. -/
def StrictBoundMC : Prop := ∀ s T v, ValidFMI Inv'' s T v → v.norm1 ≠ 0 → 13 * v.norm1 < 4 * T

end UM.Speed
