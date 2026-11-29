/-
  UM.Speed.P2Split : the split of ExtFact / RetFact (piston extension / retraction) into small,
  independently provable pieces.  Main idea: during a push the pushed blocks briefly exist twice
  (destination already moving, source not yet vacated), so a push cannot be accounted step by step.
  Instead `moveBlocks` is compared with its CASCADE-FREE SHADOW `mbCore` (same writes and block-entity
  operations, no neighbour/shape updates), which is pure and accounted in one go (`MbCoreAV`, via
  `acq_move`).  Cascades only ever lower cells along `CR`, so the real run is `Qs`-below the shadow
  (`MbSplit`).  Comparisons go to IDEAL states, never to intermediate real states; this removes the
  need for a "head guard" (an extended pusher destroyed by a cascade is rewritten by pistonExtended,
  and the ideal has it extended all along).

  Pieces (each a Prop; prove it as `theorem <name>_proof : <Name>`):
   [E1] QsSetBlock  : Qs I a → setBlock on a lands Qs-below `wr I p st`         (erasure toolkit)
   [E2] MbSplit     : real moveBlocks = oos | false & Qs-above start | Qs-below its shadow
   [E3] AVcomp      : AV composes through a middle view whose support is covered
   [E4] MbCoreAV    : the shadow's accounting (S = |toPush|, gain 3S, + 3 for an already extended pusher)
   [E5] extFact_of  : E1..E4 ⇒ ExtFact                                         (assembly)
   [R*] retraction steps, see the bottom of this file.
-/
import UM.Speed.P2Ev

namespace UM.Speed
open UM

/-- every live block entity sits on a moving cell (follows from Inv.mapLive). -/
def LiveMv (t : St) : Prop := ∀ p, t.beAt p ≠ none → (t.world p).isMoving = true

/-- Cascade-free shadow of `moveBlocks` after a successful resolve `r`, run from the state at resolve
    time: the same cell writes (as pure `wr`) and the same block-entity calls, no update cascades. -/
def mbCore (pistonPos : Pos) (dir : Dir) (sticky extending : Bool) (r : RSt) : M Bool := do
  let armPos := pistonPos.rel dir
  let toPush := r.toPush
  let s0 ← get
  let entries := toPush.zip (toPush.map s0.get)
  let pushDir := if extending then dir else dir.opp
  let mut removed : List Pos := []
  for (pos, shape) in entries.reverse do
    let dest := pos.rel pushDir
    removed := removed ++ [dest]
    modify fun s => wr s dest (BS.moving false dir)
    let id ← newBE dest (BS.moving false dir) shape dir extending false
    setBlockEntity id
  if extending then
    removed := removed ++ [armPos]
    modify fun s => wr s armPos (BS.moving sticky dir)
    let id ← newBE armPos (BS.moving sticky dir) (BS.head sticky dir false) dir true true
    setBlockEntity id
  match hmIterOrder entries removed with
  | none => return false
  | some order =>
    for (pos, _) in order do
      modify fun s => wr s pos .air
    return true

/-- [E1] erasure of one setBlock: if the real state `a` is Qs-below an ideal `I`, setting a non-BE
    cell lands Qs-below the ideal with that cell written (or runs out of fuel). -/
def QsSetBlock : Prop :=
  ∀ n site p st fl lim (I a : St), Qs I a → LiveMv I → (a.world p).hasBE = false →
    (st.hasBE = true → a.beAt p = none) →
    ((setBlock (n+1) site p st fl lim).run a).2.oos.isSome = true ∨
      Qs (wr I p st) ((setBlock (n+1) site p st fl lim).run a).2

/-- [E2] the real moveBlocks against its shadow.  `t1` = the state at resolve time (= t when
    extending; after the arm→air write when retracting). -/
def MbSplit : Prop :=
  ∀ n p dir sticky ext (t : St), LiveMv t →
    ((moveBlocks (n+1) p dir sticky ext).run t).2.oos.isSome = true ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = false ∧ Qs t ((moveBlocks (n+1) p dir sticky ext).run t).2) ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = true ∧
      ∃ t1 r, Qs t t1 ∧ (ext = true → t1 = t) ∧ LiveMv t1 ∧ resolve t1 p dir ext = some (true, r) ∧
        ((mbCore p dir sticky ext r).run t1).1 = true ∧
        Qs ((mbCore p dir sticky ext r).run t1).2 ((moveBlocks (n+1) p dir sticky ext).run t).2)

/-- [E3] AV composition through a middle view whose non-air cells are non-air at an end. -/
def AVcomp : Prop :=
  ∀ S1 G1 S2 G2 (Va Vm Vb : View), AV S1 G1 Va Vm → AV S2 G2 Vm Vb →
    (∀ p, Vm.world p ≠ .air → Va.world p ≠ .air ∨ Vb.world p ≠ .air) → AV (S1 + S2) (G1 + G2) Va Vb

/-- [E4] accounting of the shadow: S = |toPush| pushed blocks, gain 3 per pushed block, plus 3 for the
    pusher when extending a non-empty push from an already extended piston (its weight comes from
    the BE created at p+2f).  Also the facts the assembly needs about the shadow's result. -/
def MbCoreAV : Prop :=
  ∀ p dir sticky ext r (t : St), LiveMv t → resolve t p dir ext = some (true, r) →
    ((mbCore p dir sticky ext r).run t).1 = true →
    let t' := ((mbCore p dir sticky ext r).run t).2
    AV r.toPush.length
      (3 * r.toPush.length + (if ext && r.toPush != [] && (t.world p == .piston sticky dir true) then 3 else 0))
      t.view t'.view ∧
    LiveMv t' ∧ t'.world p = t.world p ∧ t'.beAt p = t.beAt p ∧
    (∀ q, t'.world q ≠ .air → t.world q ≠ .air ∨ (t'.world q).isMoving = true) ∧
    (ext = true → r.toPush ≠ [] →
      t'.view.w p = (if t.world p == .piston sticky dir true then 3 else 0) ∧
      (∀ e, (wr t' p (.piston sticky dir e)).view.w p = if e then 3 else 0))

/-- [E5] assembly target (proved from E1..E4 + the Frame framework). -/
def ExtFrom : Prop := QsSetBlock → MbSplit → AVcomp → MbCoreAV → ExtFact

/-! ## Retraction (RetFact) — step pieces, accounted on REAL states with Acq.comp (no double counting
  happens before the pull).  Suggested statements (the retraction agent fixes the exact form):
  [R1] head finish: `match ← getBE (p.rel dir) with | some id => beFinalTick n id | none => pure ()`
       gives Acq 0 0, or logs a finalTickPlace (zeroTicks rises).
  [R2] `setBlock pistonToMoving p mp` + `newBE` + `setBlockEntity`: Qs-below the ideal "p := moving with a
       source BE moved = piston, progress 0" ⇒ Acq 0 (3 - t.view.w p) (weight of p becomes rem = 3).
  [R3] updateNeighborsAt / updateNeighbourShapes: SQ.all ⇒ Qs ⇒ Acq 0 0.
  [R4] sticky piece check at p.rel dir 2: if it finds a moving cell with a live BE extending in dir it
       calls beFinalTick (0-tick, or no-op, or source → air: non-real) and sets piece := true.
  [R46] link: a NON-EMPTY pull happens only if s.view.w p = 0 (then R2's gain is 3 = the pusher's 3).
  [R5] removeBlock (p.rel dir) := air: Acq 0 0 or 0-tick (writing air never creates a real block).
  [R6] pull: MbSplit + MbCoreAV with ext = false (gain 3|toPush|).
  [R7] assembly ⇒ RetFact. -/

end UM.Speed
