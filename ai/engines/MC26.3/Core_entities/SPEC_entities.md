# Core_entities: entity framework, Entity.move, falling blocks, pistons vs entities (MC 26.3)

Scope: server side only, world = no players/mobs/fluids/item entities, randomTickSpeed 0, all chunks loaded,
block set of SPEC.md, entities = FallingBlockEntity (sand, anvil) and the 4 old-behaviour minecarts (SPEC_minecarts.md).
Refs are `[File:lines]` relative to ai/src/net/minecraft (real vineflower line numbers). Classes that were NOT in ai/src
when this was written are marked `[ext:Class:lines]`; since 2026-12-07 they are in ai/src too (see ai/notes/SOURCES.txt) (ClassInstanceMultiMap, SectionPos,
Cursor3D, RandomSource/RandomSupport). Tags were read from the jar (`data/minecraft/tags/...`).
Notation: `d` = Java double, `f` = Java float. A float constant written `0.98F` must be used as the float value and
widened to double only where Java widens (value as double given in brackets). Every `Vec3` op allocates a new vector;
keep the exact operation order shown (e.g. `a.subtract(b)` = `a + (-b)` componentwise, identical in IEEE).

Float constants used below, as doubles: 0.98F=0.9800000190734863, 0.95F=0.949999988079071, 0.49F (=0.98F/2F)=0.49000000953674316,
0.7F=0.699999988079071, 0.8F=0.800000011920929, 0.2F=0.20000000298023224, 0.500001F=0.5000010132789612,
1.0E-5F=9.999999747378752E-6, 0.4F=0.4000000059604645, 0.05F=0.05000000074505806, 0.1F=0.10000000149011612,
1.0E-4F=9.999999747378752E-5, 9.9999994E-11F=9.999999439624929E-11, Mth.square(1.0E-5F) (float square)=9.999999439624929E-11.

--------------------------------------------------------------------------------------------------------------------
## 1. Lifecycle and tick placement

### 1.1 Where entities tick [ServerLevel:395-462]
```
tickTime; blockTicks (scheduled ticks) -> fluidTicks -> raid -> chunkSource.tick -> blockEvents
if emptyTime < 300:                                   [ServerLevel:419-428]
   entityTickList.forEach(e):                          [ServerLevel:436-457]
      if e.isRemoved(): skip
      (tick freeze: no) e.checkDespawn() = no-op [Entity:3972]
      if inEntityTickingRange(chunk of e) (all loaded: yes):
         vehicle == null (no passengers in this world) -> tickNonPassenger(e)
   tickBlockEntities()                                 [ServerLevel:460]   (PistonMovingBlockEntity.tick here)
entityManager.tick()  (pending loads/unloads; no effect here)  [ServerLevel:465]
```
tickNonPassenger [ServerLevel:836-847]: `e.commonTick(); e.tick();` passengers none.
commonTick [Entity:522-533]: invulnerableTime-- if > 0; setOldPosAndRot() (xo=xOld=x, yo=yOld=y, zo=zOld=z, yRotO=yRot,
xRotO=xRot [Entity:1859-1886]); tickCount++.

WARNING (emptyTime) [ServerLevel:419-428, 817-819]: `emptyTime` is reset only when the chunk source has active tickets;
it increments each tick otherwise, and at >= 300 the ENTITY and BLOCK-ENTITY phases are skipped entirely. With no
players the test world must keep tickets (forceload / spawn chunks) or both phases stop after 300 ticks. The C engine
should assume "always ticking" and the oracle world must be set up so (state this in model.json).

### 1.2 EntityTickList order [EntityTickList:12-65]
`active` is an `Int2ObjectLinkedOpenHashMap<id, Entity>`: iteration = INSERTION order (add order). add/remove during a
forEach first copies `active` into `passive` (same order) and swaps, so the running iteration continues over the
snapshot taken at the start of the phase [EntityTickList:17-31, 46-64]:
- entities added during the entity phase are not ticked this tick (unreachable here: entities are only created in the
  blockTicks phase, see 1.3);
- entities removed during the phase are still in the snapshot but skipped by the `isRemoved()` test.
C: one array of live entities in creation order; tick a copy of the list taken at phase start, skipping removed ones.

### 1.3 Creation, ids, when ticked
- Entity id: `level.getNextEntityId()` in the Entity constructor [Entity:317] = global static
  `ENTITY_COUNTER.incrementAndGet()` skipping ids in use [ServerLevel:200, 317-325]. Only the ORDER matters (tick list,
  hash equality [Entity:432-439]); C: monotonically increasing counter.
- UUID from the entity's own random [Entity:288]: no effect.
- addFreshEntity -> addEntity -> `entityManager.addNewEntity` [ServerLevel:969-1010] -> section
  `getOrCreateSection(SectionPos.asLong(blockPosition))`, `section.add`, set level callback, then because the chunk is
  entity-ticking: startTracking, startTicking -> `entityTickList.add` immediately
  [PersistentEntitySectionManager:71-98, 116-118; ServerLevel:2019-2021].
- FallingBlockEntity is created in the blockTicks phase (FallingBlock.tick, a scheduled tick) -> it is in the tick list
  before the entity phase starts -> it is ticked in the SAME game tick it was created (first tick: time becomes 1).
  Minecarts are never created by the simulation (they exist in the initial state, tick order = their order in the
  initial list).

### 1.4 Removal [Entity:421-443, 4084-4096; PersistentEntitySectionManager:437-465]
`discard()` -> `remove(DISCARDED)` -> `setRemoved`: removalReason set (first one wins), levelCallback.onRemove: removed from
its section list, stopTicking (tick-list remove), stopTracking, uuid forgotten, empty section deleted.
AbstractMinecartContainer.remove drops its contents first when the reason destroys [AbstractMinecartContainer:74-81]
(drops ignored). Removed entities are invisible to every later query (they left the section storage).

### 1.5 Entity sections and the order of `getEntities` results (used by EVERY entity query below)
Storage: `sectionIds` = LongAVLTreeSet (sorted, signed long), `sections` = map key -> EntitySection
[EntitySectionStorage:29-30]. Key = `SectionPos.asLong(x>>4, y>>4, z>>4)` = `(x&0x3FFFFF)<<42 | (z&0x3FFFFF)<<20 | (y&0xFFFFF)`
[ext:SectionPos:216-222].
Query `forEachAccessibleNonEmptySection(bb)` [EntitySectionStorage:37-62]:
```
xMin=floor(bb.minX-2.0)>>4  yMin=floor(bb.minY-4.0)>>4  zMin=floor(bb.minZ-2.0)>>4
xMax=floor(bb.maxX+2.0)>>4  yMax=floor(bb.maxY+0.0)>>4  zMax=floor(bb.maxZ+2.0)>>4
for x = xMin..xMax:                       # ascending section x
   for key in sectionIds within [asLong(x,0,0), asLong(x,-1,-1)] ascending:
      # same x => order = (z as UNSIGNED 22-bit, then y as UNSIGNED 20-bit): z=0,1,2..,then negative z (-2^21..-1);
      # inside a z, y>=0 sections first, negative y sections after
      if yMin<=y<=yMax and zMin<=z<=zMax and section non-empty and accessible: visit section
```
Inside a section: `ClassInstanceMultiMap` = ArrayList in insertion order; `find(Class)` sub-lists keep the same relative
order [ext:ClassInstanceMultiMap:16-56]; filter `entity.getBoundingBox().intersects(bb)` (strict `<`/`>`
[AABB:241-247]) then the predicate [EntitySection:31-55]. An entity whose `blockPosition` changes section during
`setPosRaw` is removed from the old list and APPENDED to the new section's list [Entity:3945-3966 (levelCallback.onMove);
PersistentEntitySectionManager:387-404]. C: per-section vectors with append-on-enter, remove-preserving-order.
`Level.getEntities(except, bb, pred)` skips `except`, dragon parts none [Level:766-783]; class-filtered version
[Level:797-825]; `EntityGetter.getEntities(except,bb)` = NO_SPECTATORS (all) [EntityGetter:29-31];
`getEntitiesOfClass` [EntityGetter:23-25].

### 1.6 Entity fields that matter (C struct) [Entity:217-310]
position (d x,y,z) 228; blockPosition = floor(position) (updated in setPosRaw only when floor changes) 229, 3945-3966;
deltaMovement (Vec3 d) 231; yRot, xRot (f) 232-233, yRotO 234; bb (AABB) 236 — ALWAYS recomputed from position by
setPos -> `dimensions.makeBoundingBox(pos)`: `w=(f)width/2F; AABB(x-w, y, z-w, x+w, y+h, z+w)` (w,h floats widened)
[Entity:483-494; EntityDimensions:19-23] (AABB ctor sorts with min/max [AABB:22-29]); onGround 237; horizontalCollision
238; verticalCollision 239; verticalCollisionBelow 240; minorHorizontalCollision 241 (no effect); stuckSpeedMultiplier
242 (always ZERO here, see 2.9); removalReason 243; fallDistance (d) 248; xo/yo/zo, xOld/yOld/zOld 225-227, 250-252;
noPhysics (false) 253; random 254; tickCount 255; firstTick 261; pistonDeltas[3] + pistonDeltasGameTime 292-293;
mainSupportingBlockPos (Optional<BlockPos>) 298; onGroundNoBlocks 299; movementThisTick (deque, max 100) 307;
finalMovementsThisTick 308; visitedBlocks (set) 309. Per type also: FallingBlockEntity {blockState, time, dropItem,
cancelDrop, hurtEntities, fallDamageMax, fallDamagePerDistance(f)} [FallingBlockEntity:67-75]; minecarts see the other file.
Dimensions [EntityTypes:451-458, 684-687, 285-288, 484-487, 542-545]: falling_block 0.98F x 0.98F; all minecarts
0.98F x 0.7F. Eye height (0.85F*h) is never read in reachable code (no baseTick fluid/eye checks for these types).
maxUpStep() = 0.0F for both (no override) [Entity:4067-4069] -> step-up unreachable.

### 1.7 baseTick reachability
FallingBlockEntity.tick does NOT call super.tick()/baseTick [FallingBlockEntity:149-250]; AbstractMinecart.tick does NOT
call baseTick either [AbstractMinecart:280-302] (it calls checkBelowWorld, computeSpeed, handlePortal,
updateFluidInteraction itself). So for our entities `Entity.baseTick` [Entity:535-589] is UNREACHABLE as a whole.
Pieces reached through other paths: checkBelowWorld (minecarts only: `y < minY-64` -> discard) [Entity:604-608, 679-681];
handlePortal (portalProcess null -> only portalCooldown-- if > 0, no effect) [Entity:2706-2726]; computeSpeed (lastKnown
position/speed, never read by physics) [Entity:591-598]; updateFluidInteraction (no fluid -> wasTouchingWater=false,
nothing else) [Entity:1692-1716]. Fire, freezing, portals, swimming, lava: unreachable (no fire/lava/powder snow).

--------------------------------------------------------------------------------------------------------------------
## 2. Entity.move and its helpers

### 2.1 move(moverType, delta) [Entity:736-833] — reachable path (server, noPhysics=false)
```
if moverType == PISTON:
    delta = limitPistonMovement(delta)                          # 2.2
    if delta.equals(ZERO): return        # Vec3.equals uses Double.compare (-0.0 != 0.0) [Vec3:200-215]
if stuckSpeedMultiplier.lengthSqr() > 1e-7: ...                # UNREACHABLE (never set, 2.9)
delta = maybeBackOffFromEdge(delta)  = delta (identity)         [Entity:1133-1135]
movement = collide(delta)                                       # 2.3
movementLength = movement.lengthSqr()
if movementLength > 1e-7 || delta.lengthSqr() - movementLength < 1e-7:
    if fallDistance != 0.0 && movementLength >= 1.0:
        clip(position, position + normalize(movement)*min(|movement|,8), FALLDAMAGE_RESETTING, WATER)
        -> always MISS here (tag fall_damage_resetting = climbable+berry bush+cobweb, no fluids) => no effect, SKIP
    pos = position; newPosition = pos.add(movement)
    addMovementThisTick(Movement(pos, newPosition, delta))     # 2.8 (with axisDependentOriginalMovement = delta)
    setPos(newPosition)                                          # setPosRaw (section move) + bb recompute
    (recordMovement: client interpolation only, no effect)
xCollision = !Mth.equal(delta.x, movement.x)    # Mth.equal(d,d): |b-a| < 1.0E-5F  [Mth:162-164]
zCollision = !Mth.equal(delta.z, movement.z)
horizontalCollision = xCollision || zCollision
# server: isLocalInstanceAuthoritative() is always true (no controlling passenger) [Entity:3723-3735]
verticalCollision = (delta.y != movement.y)                # exact compare
verticalCollisionBelow = verticalCollision && delta.y < 0.0
setOnGroundWithMovement(verticalCollisionBelow, horizontalCollision, movement)   # 2.5
minorHorizontalCollision = ... (never read)  
effectPos = getOnPosLegacy() = getOnPos(0.2F); effectState = blockState(effectPos)   # 2.5
checkFallDamage(movement.y, onGround, effectState, effectPos)                        # 2.6
if isRemoved(): return
if canSimulateMovement() (always true here) && (|delta.y|>0 && verticalCollision || horizontalCollision):
    restituteMovementAfterCollisions(effectState, xCollision, zCollision, movement)  # 2.7
movement emission: falling block NONE -> skip; minecart EVENTS -> moveDist/flyDist/nextStep floats + game events only:
    no physics effect, SKIP  [Entity:821-826, 906-941]
f = getBlockSpeedFactor()  (f)                                                      # 2.10
deltaMovement = deltaMovement.multiply((double)f, 1.0, (double)f)
```
Note `|delta.y| > 0` is false for delta.y = ±0.0; on the server the vertical flags are recomputed even then (via the
`isLocalInstanceAuthoritative` disjunct), so a y=0 move always sets onGround=false (relevant for on-rail minecarts).

### 2.2 limitPistonMovement [Entity:1137-1168]
```
if vec.lengthSqr() <= 1e-7: return vec
t = level.gameTime; if t != pistonDeltasGameTime: pistonDeltas = {0,0,0}; pistonDeltasGameTime = t
if vec.x != 0: a = restrict(X, vec.x); return |a| <= 1.0E-5F ? ZERO : (a,0,0)
elif vec.y != 0: ... (0,a,0)   elif vec.z != 0: ... (0,0,a)   else ZERO
restrict(axis i, amount): m = Mth.clamp(amount + pistonDeltas[i], -0.51, 0.51)   # clamp: v<min?min:Math.min(v,max) [Mth:106-108]
                          amount = m - pistonDeltas[i]; pistonDeltas[i] = m; return amount
```
Only ONE axis is ever moved per piston call (first non-zero of x,y,z). The per-tick budget is ±0.51 per axis
(gameTime of the level at the BE tick).

### 2.3 collide(movement) [Entity:1177-1206]
```
aabb = bb
entityColliders = level.getEntityCollisions(this, aabb.expandTowards(movement).expandTowards(0.0, (d)maxUpStep()=0.0, 0.0))
movementStep = movement.lengthSqr() == 0.0 ? movement : collideBoundingBox(this, movement, aabb, level, entityColliders)
step-up block (maxUpStep() > 0.0F): UNREACHABLE (maxUpStep = 0 for both types) [Entity:1185-1203]
return movementStep
```
getEntityCollisions [EntityGetter:54-72]: if `testArea.getSize() < 1e-7` (getSize = (xs+ys+zs)/3.0 [AABB:267-272]) -> [];
else entities = `level.getEntities(this, testArea.inflate(1e-7), NO_SPECTATORS && this.canCollideWith(e))` (order 1.5),
shapes = `Shapes.create(e.bb)` each (world-space box -> normally an ArrayVoxelShape with 2 coords per axis; inside
[0,1]^3 it can become a cube/`block()` shape [Shapes:60-121] — keep Shapes.create exact).
canCollideWith:
- FallingBlockEntity: Entity default `e.canBeCollidedWith(this) && !sameVehicle` [Entity:2439-2441]; no entity in this world
  returns true from canBeCollidedWith (Entity default false [Entity:2443-2445], no override in VehicleEntity/minecarts/
  FallingBlockEntity) => falling blocks NEVER collide with entities.
- AbstractMinecart: `AbstractBoat.canVehicleCollide(this, e)` = `(e.canBeCollidedWith(this) || e.isPushable()) && !sameVehicle`
  [AbstractMinecart:164-167; AbstractBoat:116-118]; isPushable: minecarts true [AbstractMinecart:169-172], falling block
  false [Entity:2077-2079] => minecarts collide with OTHER MINECARTS only (as solid boxes).

collideBoundingBox [Entity:1235-1240]: `colliders = entityColliders ++ (border shape if close to border: never) ++
level.getBlockCollisions(this, aabb.expandTowards(movement))` [Entity:1254-1270]; `collideWithShapes(movement, aabb, colliders)`.

collideWithShapes [Entity:1284-1302]:
```
if shapes empty: return movement
resolved = ZERO
for axis in Direction.axisStepOrder(movement):   # |m.x| < |m.z| ? [Y,Z,X] : [Y,X,Z]   [Direction:50-51, 388-390]
   a = movement[axis]; if a != 0.0: resolved = resolved.with(axis, Shapes.collide(axis, aabb.move(resolved), shapes, a))
return resolved
```
Shapes.collide [Shapes:232-242]: `for shape in shapes (in list order): if |d| < 1e-7: return 0.0; d = shape.collide(axis, moving, d)`;
return d. ORDER MATTERS (the 1e-7 snap happens only before each shape, the last result is not snapped): entity shapes
first, then block shapes in BlockCollisions order. VoxelShape.collide [VoxelShape:247-...] per SPEC.md (grid-exact).
`aabb.move(resolved)` adds per component to min and max separately [AABB:223-225].

### 2.4 Block collisions iteration: BlockCollisions [BlockCollisions:41-108; ext:Cursor3D:20-70]
```
ctor(box): context = CollisionContext.of(entity) -> EntityCollisionContext (minecart: MinecartCollisionContext only when
           minecart_improvements is on) [CollisionContext:24-31]
   entityShape = Shapes.create(box)
   x0=floor(box.minX-1e-7)-1  x1=floor(box.maxX+1e-7)+1  (same for y, z)
iteration index i = 0..W*H*D-1: x = i % W; s = i / W; y = s % H; z = s / H      # x fastest, then y, then z
   type = (x on boundary?1:0) + (y on boundary?1:0) + (z on boundary?1:0)
   if type == 3: skip (corner)
   state = blockState(x,y,z)
   if type == 1 and !state.hasLargeCollisionShape(): skip
   if type == 2 and state != MOVING_PISTON: skip
   shape = state.getCollisionShape(level, pos, context)
   if shape == Shapes.block() (identity: full cube singleton):
        if box.intersects(x, y, z, x+1.0, y+1.0, z+1.0): yield shape.move(pos)
   else: s = shape.move(pos); if !s.isEmpty() && Shapes.joinIsNotEmpty(s, entityShape, AND): yield s
```
hasLargeCollisionShape [BlockBehaviour:567-569, 957-958]: true if no cache (dynamic shape: MOVING_PISTON) or the collision
shape leaves [0,1] on some axis. In our set: moving_piston, oak fence gate (closed, 1.5 tall), cobblestone wall (1.5),
piston_head with short=false (arm to 20/16) — dump this flag per state from the oracle with the shape table.
CollisionContext: no block of our set reads the context in getCollisionShape (checked: FenceGate, Wall, TrapDoor, Slab,
BaseRail, PistonBase, PistonHead, Honey, Slime, Observer, Note, Lamp, Anvil; default uses `state.getShape`
[BlockBehaviour:321-323]); fluids none => the context changes nothing. Rails: noCollision -> empty [Blocks:739,742,1510,3005].
Honey: `Block.column(14,0,15)` [HoneyBlock:29, 40-42]. MOVING_PISTON: `blockEntity.getCollisionShape(level,pos)` [MovingPistonBlock:100-103],
see 4.4 (depends on the BE progress and on the thread-local NOCLIP).

### 2.5 onGround, supporting block, effect position
setOnGroundWithMovement [Entity:700-704] -> checkSupportingBlock(onGround, movement) [Entity:710-730]:
```
if onGround:
   testArea = AABB(bb.minX, bb.minY - 1.0E-6, bb.minZ, bb.maxX, bb.minY, bb.maxZ)
   sup = level.findSupportingBlock(this, testArea)
   if sup present || onGroundNoBlocks: mainSupportingBlockPos = sup
   elif movement != null: mainSupportingBlockPos = findSupportingBlock(this, testArea.move(-movement.x, 0.0, -movement.z))
   onGroundNoBlocks = sup.isEmpty()            # the FIRST sup
else: onGroundNoBlocks = false; mainSupportingBlockPos = empty
```
findSupportingBlock [CollisionGetter:138-153]: iterate BlockCollisions(box) (2.4, positions only); d = pos.distToCenterSqr(position)
= (X+0.5-x)^2+(Y+0.5-y)^2+(Z+0.5-z)^2 [Vec3i:209-214]; keep pos if `d < best || d == best && (best==null || best.compareTo(pos) < 0)`
(compareTo: by y, then z, then x [Vec3i:57-63]).
getOnPos(offset f) [Entity:1098-1115]:
```
if mainSupportingBlockPos present: p = it
    if !(offset > 1.0E-5F): return p
    s = blockState(p)
    if (offset <= 0.5 && s in #fences) || s in #walls || s is FenceGateBlock: return p
    return p.atY(floor(position.y - (d)offset))
else: return (floor(x), floor(y - (d)offset), floor(z))
```
getOnPosLegacy = getOnPos(0.2F); getBlockPosBelowThatAffectsMyMovement = getOnPos(0.500001F); getOnPos() = getOnPos(1.0E-5F)
[Entity:1086-1096]. #fences = wooden fences + nether brick fence; #walls includes cobblestone_wall (jar tags): in our set the
wall and the oak fence gate make the effect position the support block itself.

### 2.6 checkFallDamage / fallOn [Entity:1598-1616]
```
if !isInWater() (always) && ya < 0.0: fallDistance -= (double)(float)ya        # NOTE float cast of ya
if onGround:
   if fallDistance > 0.0: onState.getBlock().fallOn(level, onState, pos, this, fallDistance); (game event: no effect)
   resetFallDistance()   (fallDistance = 0.0) [Entity:3010-3012]
```
fallOn in our set: default Block.fallOn -> `causeFallDamage(fallDistance * (1.0F - fallDistanceReduction), 1.0F, ...)`
(fallDistanceReduction = 0 for all our blocks; `(1.0F - 0F)` float widened) [Block:485-488]; SlimeBlock.fallOn ->
`causeFallDamage(fallDistance, 0.0F)` unless shift (never) [SlimeBlock:14-19]; HoneyBlock.fallOn -> sound/event, then
`causeFallDamage(fallDistance, 0.2F)` [HoneyBlock:44-54].
causeFallDamage: minecarts -> Entity default (not in #fall_damage_immune; propagate to passengers: none) -> false, no effect
[Entity:1622-1637]. FallingBlockEntity -> anvil chipping roll (RANDOM, 3.4) [FallingBlockEntity:257-285].
Block.bounceOn: no override in our set (only ShelfMushroom) [Block:490-491] -> no effect.

### 2.7 restituteMovementAfterCollisions [Entity:841-892]
```
restitution = getEntityBounciness() = 0.0 (no override; shift never)            [Entity:894-896]
cur = deltaMovement; out = cur
if xCollision: out.x = -cur.x * restitution          # = -0.0 for cur.x>0, +0.0 for cur.x<0 (sign kept for exactness)
if zCollision: out.z = -cur.z * restitution
bounced = restitution > 0 && (x||z)  -> false
if verticalCollision:
   if verticalCollisionBelow:
      restitution = (!(-cur.y <= g) && !effectState.is(#suppresses_bounce = {honey_block}))
                    ? max(restitution, blockBounciness(effectState.block)) : 0.0
      # g = getEffectiveGravity() = getGravity(): falling block 0.04, minecart 0.04 (0.005 in water: unreachable)
      # blockBounciness = (double)(bounceRestitution_f * 0.8F)  (float multiply; non-living)  [Entity:885-892]
      # bounceRestitution: slime 1.0F [Blocks:3039] -> 0.8F (0.800000011920929); all other blocks of our set 0
   if restitution > 0.0:
      portion = movement.y / cur.y
      gravComp = portion * g
      drag = Mth.lerp(portion, 1.0, (double)getAirDrag())   # lerp(a,p0,p1)=p0+a*(p1-p0) [Mth:578-580]; 0.98F falling block, 0.95F minecart
      bounced = true
   else: gravComp = 0.0; drag = 1.0
   out.y = (gravComp - cur.y) * drag * restitution       # evaluated left to right; restitution 0 gives ±0.0
if bounced: effectState.block.bounceOn(level, state, getBlockPosBelowThatAffectsMyMovement(), this, fallDistance) (no-op);
            game event; syncPosition
deltaMovement = out
```
Note: `cur` is the deltaMovement BEFORE the speed-factor multiply of 2.1 (this runs earlier in move).

### 2.8 Movement recording and applyEffectsFromBlocks
addMovementThisTick [Entity:960-969]: if deque size >= 100 merge the first two; append.
removeLatestMovementRecording [Entity:971-975]: removeLast if non-empty. clearMovementThisTick [Entity:977-979].
Protected no-arg applyEffectsFromBlocks (falling blocks) [Entity:943-954]:
```
final = copy(movementThisTick); movementThisTick.clear()
if final empty: final = [Movement(oldPosition()=(xOld,yOld,zOld), position)]        # no axis info
elif final.last.to.distanceToSqr(position) > (d)9.9999994E-11F: final += Movement(final.last.to, position)
applyEffectsFromBlocks(final)
```
Public applyEffectsFromBlocks(from, to) = applyEffectsFromBlocks([Movement(from,to)]) [Entity:985-987] (minecarts, pistons).
Private applyEffectsFromBlocks(list) [Entity:989-1015]:
```
if removed || noPhysics: return                                   [Entity:1017-1019]
if onGround: p = getOnPosLegacy(); s = blockState(p); s.block.stepOn(level, p, s, this)   # Slime only, 2.11
checkInsideBlocks(list, insideEffectCollector); insideEffectCollector.applyAndClear(this)   # collector: no block of
    # our set registers effects (FREEZE/FIRE/LAVA/EXTINGUISH) -> applyAndClear does nothing  [InsideBlockEffectApplier:32-96]
fire bookkeeping: remainingFireTicks stays 0 (setRemainingFireTicks(-0)); rain clearFire: no effect
```
checkInsideBlocks(movements) [Entity:1320-1351]:
```
for m in movements:
   pos = m.from; delta = m.to - m.from; left = 16
   if m.axisDependentOriginalMovement present && delta.lengthSqr() > 0.0:
      for axis in axisStepOrder(m.original):           # order from the ORIGINAL requested delta, not from delta
         a = delta[axis]; if a != 0.0: to = pos.relative(axis.positive, a)   # Vec3.relative: x + a*unit (int->d) [Vec3:303-306]
                                       left -= step(pos, to, left); pos = to
   else: left -= step(m.from, m.to, 16)
   if left <= 0: step(m.to, m.to, 1)
visitedBlocks.clear()        # dedup is per applyEffectsFromBlocks call, across all its movements
```
step(from, to, maxIter) [Entity:1353-1425]:
```
target = makeBoundingBox(to).deflate((d)1.0E-5F)
movedFar = from.distanceToSqr(to) > Mth.square(0.9999900000002526)   (double square)
last = 0
forEachBlockIntersectedBetween(from, to, target, visit(p, it)):
   if !isAlive(): stop;  if it >= maxIter: stop;  last = it
   s = blockState(p); if s.isAir(): continue
   insideBlock = (s.getEntityInsideCollisionShape == Shapes.block())  -> TRUE for every block of our set (default
                 [BlockBehaviour:325-327]; only powder snow/cauldrons/portals/tripwire override)
   if visitedBlocks.add(p.asLong()): s.entityInside(level, p, this, collector, isPrecise)   # isPrecise unused by our blocks
   continue
return last + 1
```
forEachBlockIntersectedBetween [BlockGetter:173-207], addCollisionsAlongTravel [BlockGetter:209-284], getFurthestCorner
[BlockGetter:286-...] — transcribe literally:
```
travel = to - from
if travel.lengthSqr() < (d)Mth.square(1.0E-5F) (float square = 9.999999439624929E-11):
   for p in BlockPos.betweenClosed(target):  visit(p, 0)          # floor(min)..floor(max), x fastest, then y, then z
                                                                   [BlockPos:341-345, 381-404]
else:
   seen = {}
   for p in betweenCornersInDirection(target.move(-travel), travel): visit(p,0); seen.add(p)
   n = addCollisionsAlongTravel(seen, travel, target, visit); if n < 0: stop
   for p in betweenCornersInDirection(target, travel): if seen.add(p): visit(p, n+1)
```
betweenCornersInDirection [BlockPos:507-599]: corners = floor(min), floor(max); start per axis = dir>=0 ? min : max; axes
= axisStepOrder(dir) = (A1,A2,A3); step dirs = sign(dir component >= 0 ? + : -); nested loop A1 outer, A2 middle, A3
INNER (A3 index fastest). addCollisionsAlongTravel: voxel walk of the furthest corner (getFurthestCorner as decompiled,
including its odd axis permutation [BlockGetter:286-297]) with `AABB.clip` [AABB:298-399] (dx/dy/dz thresholds 1e-7,
`clipPoint` with ±1e-7 slack), clamped hit point (±1.0E-5F), and for each hit cell `betweenCornersInDirection(cell,
oppositeCorner, deltaMove)` visiting unseen cells with iteration = hit counter. `Mth.frac(d) = d - lfloor(d)` [Mth:322-324],
`Mth.sign` [Mth:620-626].
Blocks of our set with entityInside: HoneyBlock (sliding, 2.11) and DetectorRailBlock (SPEC_minecarts.md §6). All other
blocks (incl. rails, moving piston, slime) use the empty default [BlockBehaviour:375-378].

### 2.9 Unreachable inside move (reason)
noPhysics branch [Entity:743-749]: noPhysics never set. stuckSpeedMultiplier branch [Entity:760-767]: only set by
makeStuckInBlock [Entity:3045-3048] (cobweb/berry bush/powder snow: not in set). Step-up [Entity:1185-1203]: maxUpStep 0.
World border collider [Entity:1262-1266]: far from border. Fall-reset clip [Entity:773-781]: always MISS. Movement emission:
no physics effect. isRemoved() after checkFallDamage [Entity:814-815]: fallOn never removes.

### 2.10 Block speed factor [Entity:1123-1131; AbstractMinecart:248-252]
```
Entity: s = blockState(blockPosition); f = s.block.speedFactor (f)
        (water/bubble column branch unreachable) return f == 1.0 ? blockState(getBlockPosBelowThatAffectsMyMovement()).speedFactor : f
AbstractMinecart: blockState(blockPosition) in #rails ? 1.0F : Entity version
```
speedFactor: honey 0.4F [Blocks:4760], all others 1.0F. jumpFactor (honey 0.5F) is never read (no jumping entities).

### 2.11 Block entity hooks used by entities
- SlimeBlock.stepOn [SlimeBlock:21-30]: `a=|v.y|; if a < 0.1 (shift never): s = 0.4 + a*0.2; v = v.multiply(s, 1.0, s)`.
- HoneyBlock.entityInside [HoneyBlock:56-125]:
```
isSlidingDown(pos): !onGround && y <= pos.y + 0.9375 - 1e-7 && oldY(v.y) < -0.08
                    && (|pos.x+0.5-x| + 1e-7 > ov || |pos.z+0.5-z| + 1e-7 > ov),  ov = 0.4375 + (d)(bbWidth_f / 2.0F)
oldY(d) = d / (d)0.98F + 0.08 ;  newY(d) = (d - 0.08) * (d)0.98F
doSlide: if oldY(v.y) < -0.13: k = -0.05 / oldY(v.y); v = (v.x*k, newY(-0.05), v.z*k) else v = (v.x, newY(-0.05), v.z)
         resetFallDistance()
slide effects: AbstractMinecart only -> level.getRandom().nextInt(5) twice (sound / entity event): RNG consumed, no state
```
- Detector rail: SPEC_minecarts.md §6. FallingBlockEntity also triggers DetectorRailBlock.entityInside -> checkPressed
  (state only changes if a minecart is in the search box).

--------------------------------------------------------------------------------------------------------------------
## 3. FallingBlockEntity

### 3.1 Creation: FallingBlock.tick (scheduled tick, blockTicks phase) [FallingBlock:44-61]
```
if isFree(state(pos.below())) && pos.y >= minY:
   e = FallingBlockEntity.fall(level, pos, state); this.falling(e)     # AnvilBlock.falling: e.setHurtsEntities(2.0F, 40) [AnvilBlock:78-80]
isFree(s) = s.isAir() || s in #fire || s.liquid() || s.canBeReplaced()   -> in our set: AIR only (replaceable = air only;
            checked: Blocks.java `.replaceable()` list) 
```
fall [FallingBlockEntity:94-105] + private ctor [FallingBlockEntity:82-92]:
```
e = new(type falling_block)       # id assigned here (1.3); blocksBuilding = true
e.blockState = state (waterlogged=false if it has the property: not for sand/anvil)
e.setPos(pos.x + 0.5, pos.y, pos.z + 0.5); delta = ZERO; xo,yo,zo = that position; startPos = blockPosition
level.setBlockAndUpdate(pos, AIR)   (= fluid legacy block of a dry state) -> normal block update machinery
level.addFreshEntity(e)             (1.3: ticked this same tick)
```
Defaults: time 0, dropItem true, cancelDrop false, hurtEntities false (anvil: true, fallDamagePerDistance 2.0F, max 40).
Gravity 0.04 [FallingBlockEntity:144-147]; airDrag 0.98F (Entity default [Entity:1577-1579]); emission NONE.

### 3.2 tick [FallingBlockEntity:149-250]
```
if blockState.isAir(): discard; return                      # unreachable (sand/anvil)
block = blockState.block
time++
applyGravity():  if g != 0: v = v.add(0.0, -0.04, 0.0)      [Entity:1570-1575]
move(SELF, v)                                               # §2
applyEffectsFromBlocks()                                    # §2.8 (protected version with movement list)
handlePortal()                                              # no effect
if isAlive():                                               # forceTick..Duplicate: false
   pos = blockPosition
   concrete branches: UNREACHABLE (not ConcretePowderBlock)
   if !onGround:
       if (time > 100 && (pos.y <= minY || pos.y > maxY)) || time > 600:
           (drop item if dropItem && doEntityDrops) ; discard
   else:
       cur = blockState(pos)
       v = v.multiply(0.7, -0.5, 0.7)
       if cur != MOVING_PISTON:
          if !cancelDrop:
             mayReplace = cur.canBeReplaced(DirectionalPlaceContext(.., DOWN, EMPTY, UP))   -> AIR only in our set
                    (BlockBehaviour:258-260: replaceable && (item empty ...); SlabBlock:77-81 returns false: item != slab)
             wouldContinueFalling = FallingBlock.isFree(blockState(pos.below()))          -> below is AIR
             wouldSurvive = blockState.canSurvive(level,pos) (true for sand/anvil) && !wouldContinueFalling
             if mayReplace && wouldSurvive:
                if level.setBlockAndUpdate(pos, blockState):        # true here (air -> sand/anvil)
                    discard; Fallable.onLand (anvil: level event only [AnvilBlock:83-87]; sand: none)
                    blockData null -> skip
                elif dropItem && doEntityDrops: discard; onBrokenAfterFall (event); drop
                # else (drops gamerule off): entity is NOT discarded and lives on  (edge, unreachable if setBlock succeeds)
             else: discard; if dropItem && doEntityDrops: onBrokenAfterFall (anvil event), drop (ignored)
          else (cancelDrop, i.e. anvil destroyed by chipping): discard; onBrokenAfterFall
       # cur == MOVING_PISTON: nothing (entity stays, keeps falling/resting next tick)
v = v.scale((d)0.98F)          # ALWAYS, also after discard (no effect then)
```
Placement happens DURING the entity phase with flags 3 (neighbour/shape updates, onPlace -> FallingBlock schedules a
tick in 2 [FallingBlock:24-27]).
Placement rule for our block set: the cell `blockPosition` (floor of the entity position) must be AIR and the cell below
must be non-AIR; otherwise the entity breaks (e.g. landing on a bottom slab: pos = slab cell -> break; landing inside a
rail cell -> rail not replaceable -> break; landing on a moving piston cell -> wait).

### 3.3 Unreachable in FallingBlockEntity
blockState air; concrete/water [FallingBlockEntity:162-172]; waterlogging [189-191]; blockData/BE merge [202-221];
hurtServer (no damage sources); teleport/portal [362-370]; hurtEntities entity damage list (no living entities: list empty;
BUT the anvil random roll below still happens); `handlePortal`. Items: spawnAtLocation ignored by E2.

### 3.4 Anvil fall damage roll (REACHABLE RANDOMNESS) [FallingBlockEntity:257-285]
Called from fallOn (2.6) whenever an anvil entity is onGround with fallDistance > 0 (normal blocks, slime, honey; also
inside a PISTON move):
```
if !hurtEntities: return            (sand)
k = Mth.ceil(fallDistance - 1.0); if k < 0: return
damage (f) = min(floor(k * 2.0F), 40)                     # Mth.floor(float), int -> float
(entity damage: no living entities)
if anvil && damage > 0.0F && random.nextFloat() < 0.05F + k * 0.05F:
    blockState = AnvilBlock.damage(blockState): anvil -> chipped_anvil -> damaged_anvil -> null (cancelDrop = true)
```
So any anvil whose fallDistance exceeds 1.0 at landing consumes one `nextFloat()` of its OWN entity random, which is
`RandomSource.create()` = seeded with `generateUniqueSeed()` = seedUniquifier * const ^ System.nanoTime()
[ext:RandomSource:14-16; ext:RandomSupport:41-43] => NON-DETERMINISTIC in vanilla; the outcome (chipped/damaged anvil,
or destroyed) is also outside the block set. C engine must either forbid anvil falls > 1 block or model the roll as an
input. fallDistance is the double sum of (float)-movement.y, so float rounding decides borderline cases: a rough
simulation (block-aligned start, clipped landing) gives 1-block drop fd = 1.0 -> k = 0 (no roll), 2 blocks fd = 2.0 ->
k = 1 (10% roll), 3 blocks fd = 3.000000022 -> k = 3 (20% roll, not 2) [H: python estimate, check in C/oracle].

--------------------------------------------------------------------------------------------------------------------
## 4. Pistons and entities (PistonMovingBlockEntity, BE phase)

### 4.1 tick [PistonMovingBlockEntity:291-324]
```
lastTicked = gameTime; progressO = progress
if progressO >= 1.0F: finalize (block side, already in engine)
else:
   newProgress (f) = progress + 0.5F
   moveCollidedEntities(level, pos, newProgress, this)
   moveStuckEntities(level, pos, newProgress, this)
   progress = newProgress; if progress >= 1.0F: progress = 1.0F
```
### 4.2 moveCollidedEntities [PistonMovingBlockEntity:118-174]
```
movement = getMovementDirection() = extending ? direction : direction.opposite        [210-212]
deltaProgress (d) = (double)(newProgress - progress)        # FLOAT subtraction, then widened
shape = getCollisionRelatedBlockState().getCollisionShape(level, pos)    # cached unit-cell shape
   # = movedState, except retracting SOURCE piston whose movedState is a PistonBaseBlock: PISTON_HEAD{short = progress > 0.25F,
   #   type sticky/normal from movedState, facing = movedState.facing}  [108-116]
if shape empty: return
aabb = moveByPositionAndProgress(pos, shape.bounds(), self)
     # cp = (d)getExtendedProgress(progress) = extending ? progress - 1.0F : 1.0F - progress  (float) [104-106]
     # aabb.move(pos.x + cp*dir.stepX, pos.y + cp*dir.stepY, pos.z + cp*dir.stepZ)   [232-239] (dir = BE facing, not movement)
entities = level.getEntities(null, PistonMath.getMovementArea(aabb, movement, deltaProgress).minmax(aabb))   # all entities, order 1.5
if entities empty: return
boxes = shape.toAabbs() [VoxelShape:130]; bounce = movedState is SLIME_BLOCK
for e in entities:
   if e.getPistonPushReaction() == IGNORE_ENTITY: continue     # both our types: PUSH_PULL (Entity default [Entity:3773-3775])
   if bounce && e.canSimulateMovement() (true):
       v = e.deltaMovement; replace the movement-axis component by movement.step (+-1.0 as double); e.setDeltaMovement(v)
   delta = 0.0
   for b in boxes:
       mv = PistonMath.getMovementArea(moveByPositionAndProgress(pos, b, self), movement, deltaProgress)
       if mv.intersects(e.bb):                                 # e.bb re-read each iteration (unchanged inside the loop)
           delta = max(delta, getMovement(mv, movement, e.bb)); if delta >= deltaProgress: break
   if !(delta <= 0.0):
       delta = min(delta, deltaProgress) + 0.01
       moveEntityByPiston(movement, e, delta, movement)
       if !extending && isSourcePiston: fixEntityWithinPistonBase(pos, e, movement, deltaProgress)
```
getMovement [214-230]: EAST mv.maxX - e.minX; WEST e.maxX - mv.minX; UP/default mv.maxY - e.minY; DOWN e.maxY - mv.minY;
SOUTH mv.maxZ - e.minZ; NORTH e.maxZ - mv.minZ.
PistonMath.getMovementArea(aabb, dir, amount) [PistonMath:7-26]: `d = amount*axisDir.step; lo=min(d,0); hi=max(d,0)`;
slab on the leading face: WEST (minX+lo .. minX+hi), EAST (maxX+lo .. maxX+hi), DOWN/UP/NORTH/SOUTH analogous.
`minmax` = union [AABB:213-221].

### 4.3 moveEntityByPiston [176-183], fixEntityWithinPistonBase [241-253], moveStuckEntities [185-208]
```
moveEntityByPiston(pistonDir, e, delta, movement):
   NOCLIP = pistonDir                      # thread-local: changes moving-piston collision shapes, 4.4
   prev = e.position
   e.move(PISTON, (delta*movement.stepX, delta*movement.stepY, delta*movement.stepZ))
        # minecart: AbstractMinecart.move = Entity.move + applyEffectsFromBlocks()(pos,pos) + clearMovementThisTick
   e.applyEffectsFromBlocks(prev, e.position)            # public 2-arg version (no axis info)
   e.removeLatestMovementRecording()                     # pops the movement the PISTON move recorded (if any)
   NOCLIP = null
fixEntityWithinPistonBase(pos, e, direction, deltaProgress):
   box = unit cube moved to pos; if e.bb.intersects(box):
      opp = direction.opposite
      d1 = getMovement(box, opp, e.bb) + 0.01;  d2 = getMovement(box, opp, e.bb.intersect(box)) + 0.01
      if |d1 - d2| < 0.01: d1 = min(d1, deltaProgress) + 0.01; moveEntityByPiston(direction, e, d1, opp)
moveStuckEntities (movedState is HONEY_BLOCK and movement horizontal):
   top = movedState.getCollisionShape(level,pos).max(Y) = 0.9375
   aabb = moveByPositionAndProgress(pos, AABB(0.0, top, 0.0, 1.0, 1.5000010000000001, 1.0), self)
   dp = (d)(newProgress - progress)
   for e in level.getEntities(null, aabb, pred): moveEntityByPiston(movement, e, dp, movement)   # NO +0.01 here
   pred: e.reaction == PUSH_PULL && e.onGround && (e.isSupportedBy(pos) || aabb.minX <= e.x <= aabb.maxX && aabb.minZ <= e.z <= aabb.maxZ)
```
Notes: on-rail minecarts have onGround = false (2.1), so honey only drags off-rail minecarts. The PISTON move runs the full
Entity.move: limitPistonMovement (±0.51/axis/tick), collision with blocks (moving blocks in the same direction are
non-solid via NOCLIP), onGround/fallDistance/fallOn (anvil roll possible), restitution (slime landing), block speed factor.
Slime "bounce" sets the velocity component to ±1.0 BEFORE the push; the entity then moves on its own next entity tick.

### 4.4 Moving piston collision shape for entities [PistonMovingBlockEntity:346-375]
```
head = (!extending && isSourcePiston && movedState is PistonBaseBlock) ? movedState{EXTENDED=true}.getCollisionShape : empty
if progress < 1.0 && NOCLIP == getMovementDirection(): return head
bs = isSourcePiston ? PISTON_HEAD{facing=direction, short = (extending != (1.0F - progress < 0.25F))} : movedState
ep = getExtendedProgress(progress) (f); return Shapes.or(head, bs.getCollisionShape(level,pos).move(dir.stepX*ep, dir.stepY*ep, dir.stepZ*ep))
```
`progress` here is the CURRENT progress of that BE (already advanced if it ticked earlier in this BE phase). Shape is
rebuilt per query (Shapes.or + move: exact VoxelShape ops, see SPEC.md).

### 4.5 Which entities, which order
All entities intersecting the area (both falling blocks and minecarts), in section order (1.5). No entity of ours ignores
pistons. isPushedByFluid irrelevant (no fluids). The BE phase runs after the entity phase, so a falling block or minecart
is pushed after its own tick in the same game tick.

--------------------------------------------------------------------------------------------------------------------
## 5. Entity-entity pushing
- Entity.push(Entity) [Entity:1920-1949] (generic, absMax distance) — UNREACHABLE: only called by LivingEntity/boats.
- AbstractMinecart.push(Entity) [AbstractMinecart:514-547] and pushOtherMinecart — reached only from minecart ticks
  (SPEC_minecarts.md §7). Falling blocks are never pushed (isPushable false, not a minecart) and never push.
- push(dx,dy,dz) [Entity:1961-1966]: `if all finite: v = v.add(dx,dy,dz)` (needsSync).
- Minecarts are solid to other minecarts during their own move (2.3); falling blocks pass through all entities and
  minecarts pass through falling blocks.

## 6. Reachable randomness (summary)
anvil chipping roll (entity random, nanoTime seed) — 3.4, NON-DETERMINISTIC; hopper-minecart container choice (level
random) — SPEC_minecarts.md §8, deterministic only with <= 1 candidate; honey slide / furnace particles consume RNG without
state effect.
