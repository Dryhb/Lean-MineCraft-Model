import UM.Speed.InvProg

/-! UM.Speed.InvEmit : no new power source appears during the block-event phase. Every cell holding an emitter
    (redstone block or powered observer) after phase 2 already held one before, unless a 0-tick placement
    (`finalTickPlace`) happened. Writes of an emitter state only happen through landings (phase 3), observer ticks
    (phase 1) and `finalTickPlace`. Template: InvProg / InvSlimeB. -/
namespace UM.Speed
open UM UM.Speed.X

@[reducible] def pres_dummy_id {α} (x : α) : α := x

def emitB : BS → Bool
  | .redstoneBlock => true
  | .observer _ true => true
  | _ => false

/-- allowed writes in the event phase: a non-emitter, or a 0-tick placement. -/
def OKs (site : Site) (st : BS) : Prop := emitB st = false ∨ site = .finalTickPlace

def RE (a b : St) : Prop :=
  (∃ new, b.log = new ++ a.log) ∧ ∀ p, emitB (b.world p) = true → emitB (a.world p) = true ∨ zeroTicks b ≠ zeroTicks a

theorem zt_app (new l : List Change) : zeroTicks { world := fun _ => .air, log := new ++ l } =
    (new.filter Change.isZeroTick).length + (l.filter Change.isZeroTick).length := by
  simp [zeroTicks, List.filter_append]

theorem zt_ext {a b : St} (h : ∃ new, b.log = new ++ a.log) : zeroTicks a ≤ zeroTicks b := by
  obtain ⟨new, h⟩ := h
  unfold zeroTicks; rw [h, List.filter_append, List.length_append]; omega

theorem rpe_refl (s : St) : RE s s := ⟨⟨[], rfl⟩, fun p h => Or.inl h⟩
theorem rpe_trans (a b c : St) : RE a b → RE b c → RE a c := fun h k =>
  ⟨by obtain ⟨n1, e1⟩ := h.1; obtain ⟨n2, e2⟩ := k.1; exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc]⟩,
   fun p hp => by
     have z1 := zt_ext h.1; have z2 := zt_ext k.1
     rcases k.2 p hp with hb | hb
     · rcases h.2 p hb with ha | ha
       · exact Or.inl ha
       · exact Or.inr (by omega)
     · exact Or.inr (by omega)⟩

/-- world and log unchanged. -/
theorem rpe_same {s s' : St} (h : s'.world = s.world) (hl : s'.log = s.log) : RE s s' :=
  ⟨⟨[], by rw [hl]; rfl⟩, fun p hp => by rw [h] at hp; exact Or.inl hp⟩

theorem rpe_logcons {s s' : St} (h : s'.world = s.world) (c : Change) (hl : s'.log = c :: s.log) : RE s s' :=
  ⟨⟨[c], by rw [hl]; rfl⟩, fun p hp => by rw [h] at hp; exact Or.inl hp⟩

theorem rpe_beSet (id : Nat) (f : BE → BE) : Pres RE (beSet id f) := fun s => rpe_same rfl rfl

theorem rpe_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RE (newBE p c m d e sc) := by
  intro s
  rw [show ((newBE p c m d e sc).run s).2 = ((newBE p c m d e sc).run s).2 from rfl, newBE_run]
  exact rpe_logcons rfl _ rfl

theorem rpe_getS (p : Pos) : Pres RE (getS p) := fun s => rpe_refl s
theorem rpe_beOf (id : Nat) : Pres RE (beOf id) := fun s => rpe_refl s

theorem rpe_setOos (r : String) : Pres RE (setOos r) := by
  intro s; unfold setOos; show RE s (if s.oos.isNone then _ else s)
  split
  · exact rpe_same rfl rfl
  · exact rpe_refl s

theorem rpe_scheduleTick (a b c) : Pres RE (scheduleTick a b c) := fun s => rpe_logcons rfl _ rfl
theorem rpe_blockEvent (a) : Pres RE (blockEvent a) := fun s => rpe_logcons rfl _ rfl

theorem rpe_writeCell (site p old new) (h : OKs site new) : Pres RE (writeCell site p old new) := by
  intro s
  refine ⟨⟨[.write p old new site], rfl⟩, fun q hq => ?_⟩
  show emitB (s.world q) = true ∨ zeroTicks _ ≠ zeroTicks s
  have hw : ((writeCell site p old new).run s).2.world q = if q = p then new else s.world q := rfl
  rw [hw] at hq
  by_cases hqp : q = p
  · rw [if_pos hqp] at hq
    rcases h with h | h
    · rw [h] at hq; cases hq
    · right
      subst h
      show zeroTicks ({ s with world := _, log := Change.write p old new .finalTickPlace :: s.log } : St) ≠ zeroTicks s
      simp [zeroTicks, List.filter_cons, Change.isZeroTick]
  · rw [if_neg hqp] at hq; exact Or.inl hq

set_option hygiene false in
macro "rpe_mv" : tactic => `(tactic| first
  | with_reducible exact rpe_getS _
  | with_reducible exact rpe_beOf _
  | with_reducible exact rpe_setOos _
  | with_reducible exact rpe_beSet _ _ 
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rpe_refl _
  | with_reducible exact pres_get rpe_refl
  | with_reducible refine pres_bind rpe_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rpe_refl rpe_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rpe_refl rpe_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rpe_refl rpe_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rpe_same rfl rfl | (split <;> exact rpe_same rfl rfl))
  | dsimp only
  | split)

theorem rpe_getBE (p) : Pres RE (getBE p) := by
  unfold getBE; repeat' rpe_mv
theorem rpe_removeTicker (p) : Pres RE (removeTicker p) := by
  intro s; unfold removeTicker; show RE s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rpe_same rfl rfl
theorem rpe_removeBlockEntity (p) : Pres RE (removeBlockEntity p) := by
  have := rpe_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | rpe_mv)
theorem rpe_updateTicker (id) : Pres RE (updateTicker id) := by
  have := rpe_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | rpe_mv)
theorem rpe_setBlockEntity (id) : Pres RE (setBlockEntity id) := by
  have := rpe_updateTicker id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | rpe_mv)

end UM.Speed

namespace UM.Speed
open UM UM.Speed.X

def EngE (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, OKs a0 a2 → Pres RE (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, OKs a0 a2 → Pres RE (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RE (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RE (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RE (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, (emitB a1 = false ∨ a1 = a0) → Pres RE (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RE (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RE (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RE (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RE (addAndRun n a0)) ∧
    (Pres RE (runUpdates n)) ∧
    (Pres RE (innerRun n)) ∧
    (∀ a0, Pres RE (runNext n a0)) ∧
    (∀ a0 a1, Pres RE (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RE (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RE (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RE (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RE (beFinalTick n a0)) ∧
    True ∧
    True

theorem rpe_outOfFuel {α} [Inhabited α] : Pres RE (outOfFuel : M α) :=
  pres_bind rpe_trans (rpe_setOos _) (fun _ => pres_pure rpe_refl _)

theorem engE_zero : EngE 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4 _; rw [setBlock.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2 a3 _; rw [chunkSet.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2 a3 a4 _; rw [updateOrDestroy.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rpe_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rpe_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rpe_outOfFuel
  · rw [runUpdates.eq_1]; exact rpe_outOfFuel
  · rw [innerRun.eq_1]; exact rpe_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rpe_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rpe_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rpe_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rpe_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rpe_outOfFuel
  · trivial
  · trivial

theorem rpe_playNote (st p) : Pres RE (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rpe_blockEvent _ | rpe_mv)
theorem rpe_updateShape (st p d np ns) : Pres RE (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rpe_scheduleTick _ _ _ | rpe_mv)
theorem rpe_updateFromNeighbourShapes (st p) : Pres RE (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rpe_refl rpe_trans _ _ (fun _ _ =>
    pres_bind rpe_trans (pres_bind rpe_trans (pres_get rpe_refl) (fun _ => pres_pure rpe_refl _))
      (fun _ => rpe_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rpe_step" : tactic => `(tactic| first
  | with_reducible exact rpe_playNote _ _
  | with_reducible exact rpe_updateFromNeighbourShapes _ _
  | with_reducible exact rpe_updateShape _ _ _ _ _
  | ((with_reducible refine h0 _ _ _ _ _ ?_); first | exact Or.inl rfl | assumption)
  | ((with_reducible refine h1 _ _ _ _ ?_); assumption)
  | with_reducible exact h2 _ _ _ _
  | with_reducible exact h3 _ _ _
  | with_reducible exact h4 _ _ _ _
  | ((with_reducible refine h5 _ _ _ _ _ ?_); exact Or.inl rfl)
  | with_reducible exact h6 _ _ _
  | with_reducible exact h7 _ _
  | with_reducible exact h8 _ _ _ _
  | with_reducible exact h9 _
  | with_reducible exact h10
  | with_reducible exact h11
  | with_reducible exact h12 _
  | with_reducible exact h13 _ _
  | with_reducible exact h14 _ _
  | with_reducible exact h15 _ _ _ _
  | with_reducible exact h16 _ _ _ _
  | with_reducible exact h17 _
  | with_reducible exact rpe_scheduleTick _ _ _
  | with_reducible exact rpe_blockEvent _
  | ((with_reducible refine rpe_writeCell _ _ _ _ ?_); assumption)
  | with_reducible exact rpe_getBE _
  | with_reducible exact rpe_removeBlockEntity _
  | with_reducible exact rpe_setBlockEntity _
  | with_reducible exact rpe_updateTicker _
  | exact rpe_newBE _ _ _ _ _ _
  | rpe_mv)


end UM.Speed

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X


set_option maxHeartbeats 8000000 in
theorem mbRest_rpe (n : Nat) (ih : EngE n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RE (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RE _) => g s) (by repeat' rpe_step) 
  · simp only [h]
    exact (fun (g : Pres RE _) => g s) (by repeat' rpe_step) 
  · simp only [h]
    rw [get_run_eq]
    refine (fun (g : Pres RE _) => g s) ?_
    repeat' rpe_step

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engE_succ_0 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3 a4, OKs a0 a2 → Pres RE (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hok
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_1 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3, OKs a0 a2 → Pres RE (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 hok
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_2 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3, Pres RE (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_3 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2, Pres RE (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_4 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3, Pres RE (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_5 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3 a4, (emitB a1 = false ∨ a1 = a0) → Pres RE (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hon
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  rcases hon with hon | hon
  · have hok : OKs .shapeChange a1 := Or.inl hon
    repeat' rpe_step
  · subst hon
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    exact pres_pure rpe_refl _

set_option maxHeartbeats 8000000 in
theorem engE_succ_6 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2, Pres RE (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_7 (n : Nat) (ih : EngE n) : (∀ a0 a1, Pres RE (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_8 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3, Pres RE (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_9 (n : Nat) (ih : EngE n) : (∀ a0, Pres RE (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engE_succ_10 (n : Nat) (ih : EngE n) : (Pres RE (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_11 (n : Nat) (ih : EngE n) : (Pres RE (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem updateShape_valE (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (s : St) :
    emitB ((updateShape st p d np ns).run s).1 = false ∨ ((updateShape st p d np ns).run s).1 = st := by
  cases st
  case observer f pw =>
    right; cases pw <;>
      simp only [updateShape, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
        StateT.run] <;> (try split) <;> rfl
  case head sk f sh =>
    simp only [updateShape, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  case noteBlock i k pw =>
    simp only [updateShape, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  all_goals exact Or.inr rfl

theorem engE_succ_12 (n : Nat) (ih : EngE n) : (∀ a0, Pres RE (runNext (n+1) a0)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  cases a0 with
  | shape dir ns p np flags limit =>
    intro s
    rw [runNext.eq_def]
    show RE s ((do
      let cur ← getS p
      let new ← updateShape cur p dir np ns
      updateOrDestroy n cur new p flags limit
      return none : M (Option Upd)).run s).2
    have e1 : (getS p).run s = (s.get p, s) := rfl
    simp only [bind_run, e1]
    generalize hU : (updateShape (s.get p) p dir np ns).run s = U
    obtain ⟨r, s1⟩ := U
    have hr := updateShape_valE (s.get p) p dir np ns s
    rw [hU] at hr
    have hs1 : RE s s1 := by have := rpe_updateShape (s.get p) p dir np ns s; rw [hU] at this; exact this
    exact rpe_trans _ _ _ hs1 (rpe_trans _ _ _ (h5 _ _ _ _ _ hr s1) (rpe_refl _))
  | simple p src =>
    rw [runNext.eq_def]; dsimp (config := {zeta := false}) only
    repeat' rpe_step
  | multi src blk rest =>
    cases rest <;> (rw [runNext.eq_def]; dsimp (config := {zeta := false}) only; repeat' rpe_step)

set_option maxHeartbeats 8000000 in
theorem engE_succ_13 (n : Nat) (ih : EngE n) : (∀ a0 a1, Pres RE (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

set_option maxHeartbeats 8000000 in
theorem engE_succ_14 (n : Nat) (ih : EngE n) : (∀ a0 a1, Pres RE (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engE_succ_15 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3, Pres RE (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpe_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engE_succ_16 (n : Nat) (ih : EngE n) : (∀ a0 a1 a2 a3, Pres RE (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rpe_trans _ _ _ ?_ (mbRest_rpe n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RE t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rpe_refl t | exact h0 _ _ _ _ _ (Or.inl rfl) t
  · exact rpe_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engE_succ_19 (n : Nat) (_ih : EngE n) : True := trivial

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rpe_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RE (A s f)) (hB : Pres RE B) :
    Pres RE (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engE_succ_17 (n : Nat) (ih : EngE n) : (∀ a0, Pres RE (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rpe_trans (rpe_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rpe_refl _)
  refine pres_bind rpe_trans (rpe_beSet _ _) (fun _ => ?_)
  refine pres_bind rpe_trans (rpe_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rpe_trans (rpe_beSet _ _) (fun _ => ?_)
  refine pres_bind rpe_trans (rpe_getS _) (fun x => ?_)
  refine rpe_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rpe_refl _)
  show Pres RE (if be.source = true then _ else _)
  by_cases hsrc : be.source = true
  · rw [if_pos hsrc]
    intro t
    show RE t ((pres_dummy_id (do discard (setBlock n (if be.source = true then .finalTick else .finalTickPlace) be.pos BS.air 3 512); addAndRun n (.simple be.pos BS.air.btype))).run t).2
    exact pres_bind rpe_trans (pres_discard (h0 _ _ _ _ _ (Or.inl rfl))) (fun _ => h9 _) t
  · rw [if_neg hsrc]
    exact pres_bind rpe_trans (rpe_updateFromNeighbourShapes _ _) (fun _ => pres_bind rpe_trans
      (pres_discard (h0 _ _ _ _ _ (Or.inr (by simp [hsrc])))) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem engE_succ_18 (n : Nat) (_ih : EngE n) : True := trivial

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engE_succ (n : Nat) (ih : EngE n) : EngE (n+1) :=
  ⟨engE_succ_0 n ih, engE_succ_1 n ih, engE_succ_2 n ih, engE_succ_3 n ih, engE_succ_4 n ih, engE_succ_5 n ih, engE_succ_6 n ih, engE_succ_7 n ih, engE_succ_8 n ih, engE_succ_9 n ih, engE_succ_10 n ih, engE_succ_11 n ih, engE_succ_12 n ih, engE_succ_13 n ih, engE_succ_14 n ih, engE_succ_15 n ih, engE_succ_16 n ih, engE_succ_17 n ih, engE_succ_18 n ih, engE_succ_19 n ih⟩

theorem engE (n : Nat) : EngE n := by
  induction n with
  | zero => exact engE_zero
  | succ n ih => exact engE_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem ph2_rpe (n : Nat) : Pres RE (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rpe_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RE (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engE k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | rpe_mv)

theorem re_phase2 (n : Nat) (s : St) : RE s (ph2 n s) := ph2_rpe n s
theorem re_triggerEvent (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) :
    RE s ((triggerEvent k st p b0 b1).run s).2 :=
  (engE k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

end UM.Speed


#print axioms UM.Speed.re_phase2
#print axioms UM.Speed.rp_ph1

#print axioms UM.Speed.re_phase2
