# Core_entities: minecarts (OldMinecartBehavior), MC 26.3

Companion of SPEC_entities.md (same notation: `[File:lines]` = ai/src/net/minecraft, `d` double, `f` float, generic
Entity.move / collisions / applyEffectsFromBlocks / pistons are specified there and only referenced here).
Types: Minecart, MinecartChest, MinecartHopper, MinecartFurnace; no passengers; inventories from the initial NBT.

## 1. Behaviour selection (minecart_improvements OFF)
AbstractMinecart ctor [AbstractMinecart:102-110]: `useExperimentalMovement(level) ? NewMinecartBehavior : OldMinecartBehavior`,
`useExperimentalMovement = level.enabledFeatures().contains(FeatureFlags.MINECART_IMPROVEMENTS)` [AbstractMinecart:613-615].
Feature off => OldMinecartBehavior for every minecart; also CollisionContext.of -> plain EntityCollisionContext
[CollisionContext:24-31], interpolation handler irrelevant (client), and every `useExperimentalMovement` branch in
AbstractMinecart is dead: move [406-418], applyEffectsFromBlocks [427-428], getCurrentBlockPosOrRailBelow [312-316],
pushOtherMinecart [552-554, 563 second disjunct], createMinecart rail adjust [138-142]. NewMinecartBehavior.java: unreachable.

## 2. Constants per type
| | Minecart | Chest | Hopper | Furnace |
|---|---|---|---|---|
| size | 0.98F x 0.7F (all) [EntityTypes:684-687, 285-288, 542-545, 484-487] | | | |
| isRideable | true [Minecart:60-63] | false | false | false (default [AbstractMinecart:620-622]) |
| isFurnace | false | false | false | true [MinecartFurnace:38-41] |
| container size | - | 27 [MinecartChest:40-42] | 5 [MinecartHopper:42-45] | - |
| applyNaturalSlowdown | base (§5) | container (§5) | container | furnace (§9) then base |
| getMaxSpeed | 0.4 | 0.4 | 0.4 | 0.4*0.5 = 0.2 [MinecartFurnace:69-72] |
Common: gravity `isInWater ? 0.005 : 0.04` -> 0.04 [AbstractMinecart:275-278]; airDrag 0.95F [AbstractMinecart:397-400];
maxSpeed base `isInWater ? 0.2 : 0.4` [OldMinecartBehavior:398-401]; slowdownFactor `isVehicle ? 0.997 : 0.96` -> 0.96
[OldMinecartBehavior:403-406]; isPushable true [AbstractMinecart:169-172]; piston reaction PUSH_PULL (default);
blockSpeedFactor: 1.0F if blockState(blockPosition) in #rails else Entity rule (honey 0.4F) [AbstractMinecart:248-252];
emission EVENTS (no physics effect). maxUpStep 0.

## 3. Tick (entity phase, after commonTick: xo/yo/zo, yRotO set) 
```
Minecart.tick [Minecart:65-75]:        lastYRot = yRot; AbstractMinecart.tick(); (rotationOffset: client only)
MinecartChest: AbstractMinecart.tick (no override)
MinecartHopper.tick [MinecartHopper:83-88]: consumedItemThisFrame = false; AbstractMinecart.tick(); tryConsumeItems() (§8)
MinecartFurnace.tick [MinecartFurnace:49-67]: AbstractMinecart.tick(); if fuel > 0: fuel--; if fuel <= 0: push = ZERO;
      hasFuel = fuel > 0;  if hasFuel && random.nextInt(4)==0: particle   (entity RNG consumed, no state effect)
AbstractMinecart.tick [AbstractMinecart:280-302]:
   if hurtTime > 0: hurtTime--;  if damage > 0.0F: damage -= 1.0F        (cosmetic synced data)
   checkBelowWorld()  (y < minY - 64 -> discard; container drops ignored)
   computeSpeed(); handlePortal()            (no effect)
   behavior.tick()                           (§4)
   updateFluidInteraction()                  (no fluids: nothing)
   isInLava: no
   firstTick = false
```

## 4. OldMinecartBehavior.tick (server) [OldMinecartBehavior:49-93]
```
minecart.applyGravity():  v = v.add(0.0, -0.04, 0.0)                              [Entity:1570-1575]
p = getCurrentBlockPosOrRailBelow():  (floor x, floor y, floor z); if blockState(x, y-1, z) in #rails: y--   [AbstractMinecart:308-322]
s = blockState(p); onRails = BaseRailBlock.isRail(s)  (#rails && instanceof BaseRailBlock) [BaseRailBlock:36-38]
if onRails:
    moveAlongTrack(level)                                                          (§5)
    if s is ACTIVATOR_RAIL: minecart.activateMinecart(level, p.x, p.y, p.z, s.POWERED)   # s/p from BEFORE the move (§10)
else: comeOffTrack(level)                                                          (§6)
minecart.applyEffectsFromBlocks()     # old path: applyEffectsFromBlocks(position, position); clearMovementThisTick()
                                      # [AbstractMinecart:425-433] -> SPEC_entities 2.8 (stepOn if onGround, entityInside)
xRot = 0.0F
xDiff = xo - x; zDiff = zo - z
if xDiff*xDiff + zDiff*zDiff > 0.001:
    yRot = (float)(Mth.atan2(zDiff, xDiff) * 180.0 / Math.PI)       # Mth.atan2 is a TABLE approximation [Mth:391-437]
    if flipped: yRot = yRot + 180.0F                                 (float add)
rotDiff (d) = (double)Mth.wrapDegrees(yRot - yRotO)                  # float subtract, float wrap [Mth:216-227]
if rotDiff < -170.0 || rotDiff >= 170.0: yRot = yRot + 180.0F; flipped = !flipped
xRot = xRot % 360.0F (setXRot clamps to [-90,90]); yRot = yRot % 360.0F       [Entity:4030-4048] (float %, fmodf)
pushAndPickupEntities()                                                            (§7)
```
yRot only influences physics through pushOtherMinecart (§7), but it must be exact there: Mth.atan2 uses
`fastInvSqrt` (bit trick), FRAC_BIAS = longBitsToDouble(4805340802404319232L), ASIN_TAB/COS_TAB[257] built with
Math.asin/Math.cos [Mth:46-48, 391-457, 800-806]; Mth.sin/cos use the float SIN[65536] table built with Math.sin,
index `(int)((long)(x*10430.378350470453 [+16384.0]) & 65535)` [Mth:35-39, 50-56]. Dump the three tables from the JVM
(oracle) instead of recomputing them with C libm.

## 5. moveAlongTrack [OldMinecartBehavior:95-263] (+ getPos [303-350], EXITS [AbstractMinecart:65-100])
EXITS (exit0, exit1) as Vec3i: NORTH_SOUTH (0,0,-1),(0,0,1); EAST_WEST (-1,0,0),(1,0,0); ASCENDING_EAST (-1,-1,0),(1,0,0);
ASCENDING_WEST (-1,0,0),(1,-1,0); ASCENDING_NORTH (0,0,-1),(0,-1,1); ASCENDING_SOUTH (0,-1,-1),(0,0,1);
SOUTH_EAST (0,0,1),(1,0,0); SOUTH_WEST (0,0,1),(-1,0,0); NORTH_WEST (0,0,-1),(-1,0,0); NORTH_EAST (0,0,-1),(1,0,0).
Shape property: rail -> RAIL_SHAPE (10 shapes) [RailBlock:14]; powered/activator/detector -> RAIL_SHAPE_STRAIGHT
[PoweredRailBlock:15; DetectorRailBlock:29].
```
pos = getCurrentBlockPosOrRailBelow(); state = blockState(pos)
resetFallDistance()
x,y,z = position; oldPos = getPos(x, y, z)                       # may be null
y = (d)pos.y
powerTrack = haltTrack = false
if state is POWERED_RAIL: powerTrack = state.POWERED; haltTrack = !powerTrack
slideSpeed = 0.0078125           (*0.2 in water: unreachable)
v = deltaMovement; shape = state.shape
ASCENDING_EAST: v += (-slideSpeed,0,0); y++   ASCENDING_WEST: v += (+slideSpeed,0,0); y++
ASCENDING_NORTH: v += (0,0,+slideSpeed); y++  ASCENDING_SOUTH: v += (0,0,-slideSpeed); y++     (y += 1.0)
v = deltaMovement
xD = (d)(exit1.x - exit0.x); zD = (d)(exit1.z - exit0.z); length = sqrt(xD*xD + zD*zD)
if v.x*xD + v.z*zD < 0.0: xD = -xD; zD = -zD
pow = min(2.0, sqrt(v.x*v.x + v.z*v.z))
deltaMovement = (pow*xD/length, v.y, pow*zD/length)              # left-to-right: (pow*xD)/length
(rider input block [153-168]: UNREACHABLE, no passengers)
if haltTrack:
    w = deltaMovement (the re-aimed vector above)
    if w.horizontalDistance() < 0.03: deltaMovement = ZERO else deltaMovement = w.multiply(0.5, 0.0, 0.5)   # y -> w.y*0.0
x0 = pos.x + 0.5 + exit0.x*0.5; z0 = pos.z + 0.5 + exit0.z*0.5; x1 = pos.x + 0.5 + exit1.x*0.5; z1 = ...   (int*0.5 as d)
xD = x1 - x0; zD = z1 - z0
progress = xD == 0.0 ? z - pos.z : zD == 0.0 ? x - pos.x : ((x - x0)*xD + (z - z0)*zD) * 2.0
x = x0 + xD*progress; z = z0 + zD*progress
setPos(x, y, z)                                                  # snaps onto the rail line; y = rail y (+1 on slopes)
scale = 1.0 (isVehicle false); maxSpeed = minecart.getMaxSpeed(level) (0.4; furnace 0.2)
v = deltaMovement
minecart.move(SELF, (Mth.clamp(scale*v.x, -maxSpeed, maxSpeed), 0.0, Mth.clamp(scale*v.z, -maxSpeed, maxSpeed)))
    # AbstractMinecart.move (old) = Entity.move + applyEffectsFromBlocks(pos,pos) + clearMovementThisTick [406-423]
    # Entity.move with y = 0.0: onGround := false, verticalCollision := false (SPEC_entities 2.1); a block or another
    # minecart in the way: horizontalCollision -> restitution zeroes that component (±0.0); speed factor (rails: 1.0)
if exit0.y != 0 && floor(mx) - pos.x == exit0.x && floor(mz) - pos.z == exit0.z: setPos(mx, my + exit0.y, mz)
elif exit1.y != 0 && floor(mx) - pos.x == exit1.x && floor(mz) - pos.z == exit1.z: setPos(mx, my + exit1.y, mz)
deltaMovement = minecart.applyNaturalSlowdown(deltaMovement)     # per type, below
newPos = getPos(mx, my, mz)
if newPos != null && oldPos != null:
    speed = (oldPos.y - newPos.y) * 0.05
    w = deltaMovement; h = w.horizontalDistance()
    if h > 0.0: deltaMovement = w.multiply((h + speed)/h, 1.0, (h + speed)/h)
    setPos(mx, newPos.y, mz)
xn = floor(mx); zn = floor(mz)
if xn != pos.x || zn != pos.z:
    w = deltaMovement; h = w.horizontalDistance(); deltaMovement = (h*(xn - pos.x), w.y, h*(zn - pos.z))   # int diff -> d
if powerTrack:
    w = deltaMovement; h = w.horizontalDistance()
    if h > 0.01: deltaMovement = w.add(w.x/h*0.06, 0.0, w.z/h*0.06)
    else:
       dx = w.x; dz = w.z
       if shape == EAST_WEST:  if conductor(pos.west()): dx = 0.02 elif conductor(pos.east()): dx = -0.02
       elif shape == NORTH_SOUTH: if conductor(pos.north()): dz = 0.02 elif conductor(pos.south()): dz = -0.02
       else: return                      # sloped powered rail at rest: no kick
       deltaMovement = (dx, w.y, dz)
```
`conductor(p)` = `blockState(p).isRedstoneConductor(level, p)` [AbstractMinecart:480-482] (engine's conductor table).
getPos(x,y,z) [OldMinecartBehavior:303-350]:
```
xt,yt,zt = floor; if blockState(xt, yt-1, zt) in #rails: yt--
s = blockState(xt,yt,zt); if !isRail(s): return null
x0 = xt + 0.5 + e0.x*0.5; y0 = yt + 0.0625 + e0.y*0.5; z0 = zt + 0.5 + e0.z*0.5   (and x1,y1,z1 with e1)
xD = x1-x0; yD = (y1-y0)*2.0; zD = z1-z0
progress = xD == 0.0 ? z - zt : zD == 0.0 ? x - xt : ((x-x0)*xD + (z-z0)*zD) * 2.0
x = x0 + xD*progress; y = y0 + yD*progress; z = z0 + zD*progress
if yD < 0.0: y += 1.0 elif yD > 0.0: y += 0.5
return (x, y, z)
```
getPosOffs [265-301], stepAlongTrack [352-355], getRedstoneDirection [AbstractMinecart:452-478]: never called on this path.
Natural slowdown:
- base [AbstractMinecart:484-492]: `v.multiply(0.96, 0.0, 0.96)` (water *0.95F: unreachable). Used by Minecart, and by
  Furnace after its own step (§9).
- containers (Chest, Hopper) override WITHOUT calling super [AbstractMinecartContainer:100-113]:
  ```
  keep (f) = 0.98F
  if lootTable == null: emptiness = 15 - getRedstoneSignalFromContainer(this); keep += emptiness * 0.001F   (float ops)
  (water: keep *= 0.95F, unreachable)
  return v.multiply((d)keep, 0.0, (d)keep)
  ```
  getRedstoneSignalFromContainer [AbstractContainerMenu:766-782]:
  `total (f) = 0; for i < size: if stack non-empty: total += (float)count / getMaxStackSize(stack); total /= size;
   return Mth.lerpDiscrete(total, 0, 15) = 0 + floor(total * 14) + (total > 0 ? 1 : 0)` [Mth:545-548]
  with getMaxStackSize(stack) = min(99, stack.maxStackSize) [Container:34-40] (item data: 64/16/1). Containers with a
  loot table keep 0.98F. y always becomes v.y*0.0 (= -0.0 for negative v.y).

## 6. Off rails: comeOffTrack [AbstractMinecart:383-395]
```
m = getMaxSpeed(level); v = deltaMovement
deltaMovement = (Mth.clamp(v.x, -m, m), v.y, Mth.clamp(v.z, -m, m))
if onGround (from the previous move): deltaMovement = deltaMovement.scale(0.5)
move(SELF, deltaMovement)          # AbstractMinecart.move: Entity.move + applyEffectsFromBlocks(pos,pos) + clear
if !onGround: deltaMovement = deltaMovement.scale((d)0.95F)
```
Landing on slime: SPEC_entities 2.7 with drag 0.95F; on honey: no bounce (#suppresses_bounce), speed factor 0.4F,
sliding (entityInside); off-rail on slime: stepOn runs in EVERY applyEffectsFromBlocks call while onGround (here: once
inside move, once in tick §4 => twice per tick).

## 7. Minecart-minecart interaction
(a) Solid collision during Entity.move: other minecarts' boxes are colliders (SPEC_entities 2.3).
(b) pushAndPickupEntities [OldMinecartBehavior:357-384], run at the end of the minecart's own tick:
```
hitbox = bb.inflate((d)0.2F, 0.0, (d)0.2F)
if isRideable() (Minecart only) && v.horizontalDistanceSqr() >= 0.01:
    for e in level.getEntities(this, hitbox, pushableBy(this)):   # pushable && team rules (no teams) -> minecarts only
        e is AbstractMinecart -> e.push(this)                  # startRiding branch unreachable (no pushable non-minecart)
else:
    for e in level.getEntities(this, hitbox):                  # all entities, then filter
        if !hasPassenger(e) && e.isPushable() && e instanceof AbstractMinecart: e.push(this)
return false
```
(both branches therefore call `other.push(this)` for every other minecart intersecting the hitbox, in section order).
AbstractMinecart.push(entity) executed ON `other` (this = other, entity = the ticking cart) [AbstractMinecart:514-547]:
```
xa = entity.x - x; za = entity.z - z; dd = xa*xa + za*za
if dd >= (d)1.0E-4F:
   dd = sqrt(dd); xa /= dd; za /= dd; pow = min(1/dd, 1.0)  (written: pow = 1.0/dd; if pow > 1.0: pow = 1.0)
   xa *= pow; za *= pow; xa *= (d)0.1F; za *= (d)0.1F; xa *= 0.5; za *= 0.5
   entity is AbstractMinecart -> pushOtherMinecart(entity, xa, za)          (non-minecart branch unreachable)
```
pushOtherMinecart(other, xa, za) [AbstractMinecart:549-583]:
```
dir = Vec3(other.x - x, 0.0, other.z - z).normalize()      # normalize: |v| < 1.0E-5F -> ZERO [Vec3:87-90]
r = yRot * (float)(PI/180.0)   (float multiply)
facing = Vec3(Mth.cos(r), 0.0, Mth.sin(r)).normalize()     # table trig of THIS cart's yRot
dot = |dir.dot(facing)|
if !(dot < (d)0.8F):
    m = deltaMovement; o = other.deltaMovement
    if other.isFurnace() && !isFurnace(): this.v = m.multiply(0.2,1.0,0.2); this.push(o.x - xa, 0.0, o.z - za);
                                          other.v = o.multiply(0.95,1.0,0.95)
    elif !other.isFurnace() && isFurnace(): other.v = o.multiply(0.2,1.0,0.2); other.push(m.x + xa, 0.0, m.z + za);
                                          this.v = m.multiply(0.95,1.0,0.95)
    else: xdd = (o.x + m.x)/2.0; zdd = (o.z + m.z)/2.0
          this.v = m.multiply(0.2,1.0,0.2); this.push(xdd - xa, 0.0, zdd - za)
          other.v = o.multiply(0.2,1.0,0.2); other.push(xdd + xa, 0.0, zdd + za)
```
`push(dx,dy,dz)`: v = v.add(...) if all finite [Entity:1961-1966]. Pushes take effect on the NEXT moves; a pair of carts
is processed twice per tick (once from each cart's tick, with the roles swapped), order = tick-list order.
Falling blocks: no interaction with minecarts at all (not pushable, not collidable either way).

## 8. Hopper minecart without block containers [MinecartHopper:97-117; HopperBlockEntity:217-245, 366-397]
`tryConsumeItems` (end of tick): `if alive && enabled && !consumedItemThisFrame && suckInItems(): consumed = true`.
suckInItems:
```
bp = BlockPos.containing(x, (y + 0.5) + 1.0, z)          # getLevelY = y + 0.5 [MinecartHopper:68-71]
container = block container at bp (none of our blocks is a container / WorldlyContainerHolder)
         ?: getEntityContainer(x, y + 1.5, z): entities in AABB(x-0.5, y+1.0, z-0.5, x+0.5, y+2.0, z+0.5) that are Container
            && alive (chest/hopper minecarts) -> if non-empty: list.get(level.getRandom().nextInt(list.size()))
if container != null:
    for slot in 0..size-1 (DOWN, plain container):  tryTakeInItemFromSlot(hopper, container, slot)  -> first success wins
        # non-empty stack: remove 1, addItem into hopper slots 0..4: empty slot -> put; same item+components and
        # count < max -> merge; on failure restore the source count  [HopperBlockEntity:247-264, 281-348]
    return result
else: (isGridAligned false) item entities above: none; second item-entity scan [MinecartHopper:109-114]: none -> false
```
So the hopper minecart changes state ONLY when a chest/hopper minecart's box intersects that 1x1x1 box above it: it then
moves one item per tick (changing both fill levels and hence both slowdowns, §5). With >= 2 candidates the choice uses
the LEVEL random (nanoTime-seeded, non-deterministic); with exactly 1 candidate `nextInt(1)` = 0 (still consumes RNG).
Items need an item model (id, components, max stack size) in C; if inventories must stay static, forbid this geometry.
`enabled` is set only by activator rails (§10). Hopper `setChanged` is a no-op [AbstractMinecartContainer:65-67].

## 9. Furnace minecart [MinecartFurnace:25-160]
fuel (int, NBT short "Fuel"), push (Vec3, NBT PushX/PushZ, y = 0) are set only by the initial NBT (addFuel needs a player).
Per tick: §3 (fuel--, push = ZERO when fuel <= 0, AFTER the movement of this tick).
applyNaturalSlowdown [84-98]:
```
if push.lengthSqr() > 1e-7:
    push = (push.horizontalDistanceSqr() > 1.0E-4 && v.horizontalDistanceSqr() > 0.001)
           ? push.projectedOn(v).normalize().scale(push.length()) : push          [100-106]
           # projectedOn: onto.lengthSqr()==0 ? onto : onto.scale(this.dot(onto)).scale(1.0/onto.lengthSqr()) [Vec3:327-329]
    nv = v.multiply(0.8, 0.0, 0.8).add(push)          (water *0.1: unreachable)
else: nv = v.multiply(0.98, 0.0, 0.98)
return base slowdown(nv) = nv.multiply(0.96, 0.0, 0.96)
```
getMaxSpeed 0.2 (used in moveAlongTrack/comeOffTrack clamps). Furnace in pushOtherMinecart: §7.

## 10. Activator rail effects (`activateMinecart(level, x, y, z, powered)`, called after moveAlongTrack when the rail
under the cart at the START of the tick is an activator rail)
- Minecart [Minecart:44-58]: if powered: (eject: no passengers); if hurtTime == 0: hurtDir = -hurtDir, hurtTime = 10,
  damage = 50.0F, markHurt. Cosmetic only (damage decays 1/tick in tick, never destroys: destruction needs hurtServer).
- Hopper [MinecartHopper:47-53]: enabled = !powered.
- Chest, Furnace: default no-op [AbstractMinecart:328-329].

## 11. Detector rails (entityInside -> checkPressed) [DetectorRailBlock:48-108, 154-163]
Called from every applyEffectsFromBlocks of ANY entity whose deflated box touches the rail cell (minecarts: after every
move incl. piston moves, and once more in §4; falling blocks: along their path):
```
entityInside: if !state.POWERED: checkPressed(level, pos, state)
checkPressed: if canSurvive && blockState(pos) is this rail:
   pressed = !getEntitiesOfClass(AbstractMinecart, AABB(x+0.2, y, z+0.2, x+1-0.2, y+1-0.2, z+1-0.2)).isEmpty()
             # x+1-0.2 evaluated as int (x+1) then -0.2; strict intersects with cart bb
   if pressed && !was: set POWERED=true (setBlockAndUpdate, flags 3); updatePowerToConnected (neighborChanged on the
                       RailState connections); updateNeighborsAt(pos); updateNeighborsAt(pos.below()); setBlocksDirty
   if !pressed && was: same with POWERED=false
   if pressed: scheduleTick(pos, this, 20)
   updateNeighbourForOutputSignal(pos)  -> no-op without comparators [Level:1008-1024]
scheduled tick: if POWERED: checkPressed (unpowering path)            [DetectorRailBlock:59-64]
```
These block updates run in the ENTITY phase (or BE phase for piston pushes) through the engine's normal update code.
Analog output (comparators) [132-152]: irrelevant (no comparators). RailState / rail shape updates: block side.

## 12. Pistons and minecarts
PistonMovingBlockEntity pushes minecarts exactly like other entities (SPEC_entities §4): `move(PISTON, ..)` = Entity.move
(limit ±0.51/axis/tick) + applyEffectsFromBlocks(pos,pos) + clearMovementThisTick, then the explicit
applyEffectsFromBlocks(prev, now) and removeLatestMovementRecording (deque already empty for carts). onRails is NOT
reset in the old behaviour [AbstractMinecart:416-418 is the experimental branch]. Slime pushes set the velocity
component to ±1.0 (later clamped to ±0.4 by moveAlongTrack / comeOffTrack). Honey drags only onGround carts, i.e. off-rail
carts (on-rail carts have onGround=false).

## 13. Unreachable (reason)
NewMinecartBehavior and all `useExperimentalMovement` branches (feature off). Passenger code: rider input
[OldMinecartBehavior:153-168], startRiding [369], scale 0.75 / slowdown 0.997 (isVehicle false), ejectPassengers,
dismount [AbstractMinecart:185-246]. Water/lava branches (gravity 0.005, max speed 0.2, slideSpeed*0.2, 0.95F, lava
ignite/hurt) — no fluids. Damage/destruction: hurtServer/destroy [VehicleEntity:35-79] (no damage sources: anvils hurt
living entities only), container drops on destroy. Client branches [OldMinecartBehavior:86-92; Minecart:71-74, 78-85].
MinecartFurnace.addFuel/interact (no players). Loot tables (only if present in NBT: then keep = 0.98F). getPosOffs,
getRedstoneDirection, stepAlongTrack (new behaviour only). Comparator output of detector rails.

## 14. Randomness reachable in minecart paths
- Hopper minecart choosing among container minecarts above: `level.getRandom()` (Level.random = RandomSource.create(),
  nanoTime seed [Level:121; ext:RandomSupport:41-43]) — non-deterministic when >= 2 candidates.
- Honey slide effects on minecarts: level random nextInt(5) x2 — consumed, no state effect.
- Furnace particles: entity random nextInt(4) when fueled — consumed, no state effect.
- No other RNG in these paths. (Anvil roll: SPEC_entities 3.4.)
