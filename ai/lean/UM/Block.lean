/-
  UM.Block : block types, block states, static block properties.
  Registrations: [Blocks:...]; property defaults: [BlockBehaviour:1022-1030].
-/
import UM.Basic

namespace UM

/-- NoteBlockInstrument [NoteBlockInstrument:9-35]. Only four values arise from blocks of the model;
    the others are kept abstractly (base-block kind vs mob-head kind) since they can sit in an initial world. -/
inductive Instr
  | harp | basedrum | hat | bass
  | otherBase (k : Nat)   -- SNARE .. TRUMPET_WEATHERED (Type.BASE_BLOCK)
  | mobHead (k : Nat)     -- ZOMBIE .. CUSTOM_HEAD (Type.MOB_HEAD / CUSTOM)
  deriving DecidableEq, Repr, Inhabited

/-- worksAboveNoteBlock = type != BASE_BLOCK [NoteBlockInstrument:63-65] -/
def Instr.worksAbove : Instr → Bool
  | .mobHead _ => true
  | _ => false

/-- Block identity (`state.is(Blocks.X)`). Piston and sticky piston are different blocks. -/
inductive BType
  | air | sandstone | glass | terracotta | redstoneBlock | slime | honey
  | observer | noteBlock | lamp | piston | stickyPiston | head | moving | trapdoor
  deriving DecidableEq, Repr, Inhabited

/-- Block states. Every property that can appear is kept (see ASSUMPTIONS S1). -/
inductive BS
  | air
  | sandstone
  | glass
  | terracotta (f : Dir)                                   -- cyan glazed terracotta, FACING (inert)
  | redstoneBlock
  | slime
  | honey
  | observer (f : Dir) (powered : Bool)                    -- [ObserverBlock:24-27]
  | noteBlock (i : Instr) (note : Nat) (powered : Bool)    -- [NoteBlock:42-45]
  | lamp (lit : Bool)                                      -- [RedstoneLampBlock:18-21]
  | piston (sticky : Bool) (f : Dir) (extended : Bool)     -- [PistonBaseBlock], sticky = STICKY_PISTON block
  | head (sticky : Bool) (f : Dir) (short : Bool)          -- [PistonHeadBlock] TYPE, FACING, SHORT
  | moving (sticky : Bool) (f : Dir)                       -- [MovingPistonBlock] TYPE, FACING
  | trapdoor (f : Dir) (top : Bool) (opened : Bool) (powered : Bool)  -- iron trapdoor [TrapDoorBlock], no waterlogging
  deriving DecidableEq, Repr, Inhabited

namespace BS

def btype : BS → BType
  | air => .air | sandstone => .sandstone | glass => .glass
  | terracotta _ => .terracotta | redstoneBlock => .redstoneBlock | slime => .slime | honey => .honey
  | observer .. => .observer | noteBlock .. => .noteBlock | lamp _ => .lamp
  | piston false .. => .piston | piston true .. => .stickyPiston
  | head .. => .head | moving .. => .moving | trapdoor .. => .trapdoor

/-- isAir: AIR (.air() property) [Blocks:66, 4249-4251] -/
def isAir : BS → Bool
  | air => true
  | _ => false

inductive PushReaction | pushPull | push | popped | immoveable
  deriving DecidableEq, Repr

/-- getPistonPushReaction: default PUSH_PULL [BlockBehaviour:1022];
    pistons IMMOVEABLE [Blocks:5661-5668]; head IMMOVEABLE [Blocks:869-873]; glazed terracotta PUSH [Blocks:3780]. -/
def pushReaction : BS → PushReaction
  | piston .. | head .. => .immoveable
  | terracotta _ => .push
  | _ => .pushPull

/-- destroySpeed == -1: only MOVING_PISTON (strength -1) [Blocks:891-897]. -/
def unbreakable : BS → Bool
  | moving .. => true
  | _ => false

/-- hasBlockEntity: only MOVING_PISTON (BaseEntityBlock) in this block set. -/
def hasBE : BS → Bool
  | moving .. => true
  | _ => false

/-- isRedstoneConductor. Default = collision shape is a full block [BlockBehaviour:1030].
    never: glass [Blocks:675], redstone block [Blocks:2973], observer [Blocks:3762], pistons [Blocks:5665],
    moving piston [Blocks:891-902]. Not full shape: air, honey [HoneyBlock:29,40], piston head.
    Full shape (conductor): sandstone, glazed terracotta, slime, note block, lamp. -/
def conductor : BS → Bool
  | sandstone | terracotta _ | slime | noteBlock .. | lamp _ => true
  | _ => false

/-- getSignal(state, dir): observer [ObserverBlock:108-111], redstone block = ownSignal 15 [PoweredBlock:19-21,
    BlockBehaviour:367-369]; default 0. -/
def signal : BS → Dir → Nat
  | observer f true, d => if f = d then 15 else 0
  | redstoneBlock, _ => 15
  | _, _ => 0

/-- getDirectSignal: observer = getSignal [ObserverBlock:103-106]; default 0 [BlockBehaviour:380-382]
    (so a redstone block does NOT strongly power a conductor). -/
def directSignal : BS → Dir → Nat
  | observer f true, d => if f = d then 15 else 0
  | _, _ => 0

/-- instrument() from block properties; default HARP [BlockBehaviour:1024].
    glass HAT [Blocks:670], sandstone BASEDRUM [Blocks:698], note block BASS [Blocks:711],
    observer BASEDRUM [Blocks:3759], glazed terracotta BASEDRUM [Blocks:3777]. -/
def instrument : BS → Instr
  | glass => .hat
  | sandstone | observer .. | terracotta _ => .basedrum
  | noteBlock .. => .bass
  | _ => .harp

/-- FACING of piston-like states (used where Java reads state.getValue(FACING)). -/
def facing : BS → Dir
  | piston _ f _ | head _ f _ | moving _ f | observer f _ | terracotta f => f
  | _ => .north

end BS

end UM
