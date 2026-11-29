/-
  UM.Basic : directions, positions, the three direction orders, Java int hashing.
  Tags [File:line] refer to ../src/net/minecraft/... (Minecraft 26.3, vineflower decompile).
-/
namespace UM

/-- [Direction:35-40]  enum order DOWN, UP, NORTH, SOUTH, WEST, EAST. -/
inductive Dir | down | up | north | south | west | east
  deriving DecidableEq, Repr, Inhabited, BEq

inductive Axis | x | y | z
  deriving DecidableEq, Repr

namespace Dir

def opp : Dir → Dir
  | down => up | up => down | north => south | south => north | west => east | east => west

/-- (dx, dy, dz) [Direction:35-40] -/
def step : Dir → Int × Int × Int
  | down => (0, -1, 0) | up => (0, 1, 0) | north => (0, 0, -1)
  | south => (0, 0, 1) | west => (-1, 0, 0) | east => (1, 0, 0)

def axis : Dir → Axis
  | down | up => .y | north | south => .z | west | east => .x

/-- get3DDataValue [Direction:35-40] -/
def data3d : Dir → Nat
  | down => 0 | up => 1 | north => 2 | south => 3 | west => 4 | east => 5

/-- from3DDataValue i = BY_3D_DATA[abs(i % 6)] [Direction:62] (i is non-negative here). -/
def from3d (i : Nat) : Dir :=
  match i % 6 with
  | 0 => down | 1 => up | 2 => north | 3 => south | 4 => west | _ => east

/-- Direction.values() [Direction:35-40]: D,U,N,S,W,E. -/
def values : List Dir := [down, up, north, south, west, east]

end Dir

/-- NeighborUpdater.UPDATE_ORDER [NeighborUpdater:18]: W,E,D,U,N,S. -/
def updateOrder : List Dir := [.west, .east, .down, .up, .north, .south]

/-- BlockBehaviour.UPDATE_SHAPE_ORDER [BlockBehaviour:85-87]: W,E,N,S,D,U. -/
def shapeOrder : List Dir := [.west, .east, .north, .south, .down, .up]

/-- Absolute block position (BlockPos). -/
structure Pos where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Pos

/-- BlockPos.relative(dir, k) -/
def rel (p : Pos) (d : Dir) (k : Int := 1) : Pos :=
  let (dx, dy, dz) := d.step
  ⟨p.x + k * dx, p.y + k * dy, p.z + k * dz⟩

def up (p : Pos) : Pos := p.rel .up
def down (p : Pos) : Pos := p.rel .down

/-- Two's-complement wrap of an integer to 32 bits (Java int arithmetic). -/
def wrap32 (i : Int) : UInt32 := UInt32.ofNat (i % 4294967296).toNat

/-- Vec3i.hashCode [Vec3i:53-55] = (y + z*31)*31 + x  (int overflow = arithmetic mod 2^32). -/
def hash (p : Pos) : UInt32 := wrap32 ((p.y + p.z * 31) * 31 + p.x)

end Pos

/-- java.util.HashMap.hash: h ^ (h >>> 16). -/
def spread (h : UInt32) : UInt32 := h ^^^ (h >>> 16)

/-- HashMap bucket index for capacity `cap` (a power of two): (cap-1) & hash. -/
def bucket (cap : Nat) (p : Pos) : Nat := (spread p.hash).toNat % cap

end UM
