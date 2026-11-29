import UM.Speed.InvEmit

/-! UM.Speed.InvRet : no new retracted piston appears (copy of InvEmit with retB for emitB). Original text: no new power source appears during the block-event phase. Every cell holding an emitter
    (redstone block or powered observer) after phase 2 already held one before, unless a 0-tick placement
    (`finalTickPlace`) happened. Writes of an emitter state only happen through landings (phase 3), observer ticks
    (phase 1) and `finalTickPlace`. Template: InvProg / InvSlimeB. -/
namespace UM.Speed
open UM UM.Speed.X

@[reducible] def pres_dummy_idR {α} (x : α) : α := x

def retB : BS → Bool
  | .piston _ _ false => true
  | _ => false

/-- allowed writes in the event phase: a non-emitter, or a 0-tick placement. -/
def OKr (site : Site) (st : BS) : Prop := retB st = false ∨ site = .finalTickPlace

def RR (a b : St) : Prop :=
  (∃ new, b.log = new ++ a.log) ∧ ∀ p, retB (b.world p) = true → retB (a.world p) = true ∨ zeroTicks b ≠ zeroTicks a

theorem zt_appR (new l : List Change) : zeroTicks { world := fun _ => .air, log := new ++ l } =
    (new.filter Change.isZeroTick).length + (l.filter Change.isZeroTick).length := by
  simp [zeroTicks, List.filter_append]

theorem zt_extR {a b : St} (h : ∃ new, b.log = new ++ a.log) : zeroTicks a ≤ zeroTicks b := by
  obtain ⟨new, h⟩ := h
  unfold zeroTicks; rw [h, List.filter_append, List.length_append]; omega

theorem rpr_refl (s : St) : RR s s := ⟨⟨[], rfl⟩, fun p h => Or.inl h⟩
theorem rpr_trans (a b c : St) : RR a b → RR b c → RR a c := fun h k =>
  ⟨by obtain ⟨n1, e1⟩ := h.1; obtain ⟨n2, e2⟩ := k.1; exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc]⟩,
   fun p hp => by
     have z1 := zt_extR h.1; have z2 := zt_extR k.1
     rcases k.2 p hp with hb | hb
     · rcases h.2 p hb with ha | ha
       · exact Or.inl ha
       · exact Or.inr (by omega)
     · exact Or.inr (by omega)⟩

/-- world and log unchanged. -/
theorem rpr_same {s s' : St} (h : s'.world = s.world) (hl : s'.log = s.log) : RR s s' :=
  ⟨⟨[], by rw [hl]; rfl⟩, fun p hp => by rw [h] at hp; exact Or.inl hp⟩

theorem rpr_logcons {s s' : St} (h : s'.world = s.world) (c : Change) (hl : s'.log = c :: s.log) : RR s s' :=
  ⟨⟨[c], by rw [hl]; rfl⟩, fun p hp => by rw [h] at hp; exact Or.inl hp⟩

theorem rpr_beSet (id : Nat) (f : BE → BE) : Pres RR (beSet id f) := fun s => rpr_same rfl rfl

theorem rpr_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RR (newBE p c m d e sc) := by
  intro s
  rw [show ((newBE p c m d e sc).run s).2 = ((newBE p c m d e sc).run s).2 from rfl, newBE_run]
  exact rpr_logcons rfl _ rfl

theorem rpr_getS (p : Pos) : Pres RR (getS p) := fun s => rpr_refl s
theorem rpr_beOf (id : Nat) : Pres RR (beOf id) := fun s => rpr_refl s

theorem rpr_setOos (r : String) : Pres RR (setOos r) := by
  intro s; unfold setOos; show RR s (if s.oos.isNone then _ else s)
  split
  · exact rpr_same rfl rfl
  · exact rpr_refl s

theorem rpr_scheduleTick (a b c) : Pres RR (scheduleTick a b c) := fun s => rpr_logcons rfl _ rfl
theorem rpr_blockEvent (a) : Pres RR (blockEvent a) := fun s => rpr_logcons rfl _ rfl

theorem rpr_writeCell (site p old new) (h : OKr site new) : Pres RR (writeCell site p old new) := by
  intro s
  refine ⟨⟨[.write p old new site], rfl⟩, fun q hq => ?_⟩
  show retB (s.world q) = true ∨ zeroTicks _ ≠ zeroTicks s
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
macro "rpr_mv" : tactic => `(tactic| first
  | with_reducible exact rpr_getS _
  | with_reducible exact rpr_beOf _
  | with_reducible exact rpr_setOos _
  | with_reducible exact rpr_beSet _ _ 
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rpr_refl _
  | with_reducible exact pres_get rpr_refl
  | with_reducible refine pres_bind rpr_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rpr_refl rpr_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rpr_refl rpr_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rpr_refl rpr_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rpr_same rfl rfl | (split <;> exact rpr_same rfl rfl))
  | dsimp only
  | split)

theorem rpr_getBE (p) : Pres RR (getBE p) := by
  unfold getBE; repeat' rpr_mv
theorem rpr_removeTicker (p) : Pres RR (removeTicker p) := by
  intro s; unfold removeTicker; show RR s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rpr_same rfl rfl
theorem rpr_removeBlockEntity (p) : Pres RR (removeBlockEntity p) := by
  have := rpr_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | rpr_mv)
theorem rpr_updateTicker (id) : Pres RR (updateTicker id) := by
  have := rpr_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | rpr_mv)
theorem rpr_setBlockEntity (id) : Pres RR (setBlockEntity id) := by
  have := rpr_updateTicker id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | rpr_mv)

end UM.Speed

namespace UM.Speed
open UM UM.Speed.X

def EngR (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, OKr a0 a2 → Pres RR (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, OKr a0 a2 → Pres RR (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RR (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RR (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RR (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, (retB a1 = false ∨ a1 = a0) → Pres RR (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RR (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RR (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RR (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RR (addAndRun n a0)) ∧
    (Pres RR (runUpdates n)) ∧
    (Pres RR (innerRun n)) ∧
    (∀ a0, Pres RR (runNext n a0)) ∧
    (∀ a0 a1, Pres RR (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RR (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RR (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RR (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RR (beFinalTick n a0)) ∧
    True ∧
    True

theorem rpr_outOfFuel {α} [Inhabited α] : Pres RR (outOfFuel : M α) :=
  pres_bind rpr_trans (rpr_setOos _) (fun _ => pres_pure rpr_refl _)

theorem engR_zero : EngR 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4 _; rw [setBlock.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2 a3 _; rw [chunkSet.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2 a3 a4 _; rw [updateOrDestroy.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rpr_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rpr_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rpr_outOfFuel
  · rw [runUpdates.eq_1]; exact rpr_outOfFuel
  · rw [innerRun.eq_1]; exact rpr_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rpr_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rpr_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rpr_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rpr_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rpr_outOfFuel
  · trivial
  · trivial

theorem rpr_playNote (st p) : Pres RR (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rpr_blockEvent _ | rpr_mv)
theorem rpr_updateShape (st p d np ns) : Pres RR (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rpr_scheduleTick _ _ _ | rpr_mv)
theorem rpr_updateFromNeighbourShapes (st p) : Pres RR (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rpr_refl rpr_trans _ _ (fun _ _ =>
    pres_bind rpr_trans (pres_bind rpr_trans (pres_get rpr_refl) (fun _ => pres_pure rpr_refl _))
      (fun _ => rpr_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rpr_step" : tactic => `(tactic| first
  | with_reducible exact rpr_playNote _ _
  | with_reducible exact rpr_updateFromNeighbourShapes _ _
  | with_reducible exact rpr_updateShape _ _ _ _ _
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
  | with_reducible exact rpr_scheduleTick _ _ _
  | with_reducible exact rpr_blockEvent _
  | ((with_reducible refine rpr_writeCell _ _ _ _ ?_); assumption)
  | with_reducible exact rpr_getBE _
  | with_reducible exact rpr_removeBlockEntity _
  | with_reducible exact rpr_setBlockEntity _
  | with_reducible exact rpr_updateTicker _
  | exact rpr_newBE _ _ _ _ _ _
  | rpr_mv)


end UM.Speed

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X


set_option maxHeartbeats 8000000 in
theorem mbRest_rpr (n : Nat) (ih : EngR n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RR (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RR _) => g s) (by repeat' rpr_step) 
  · simp only [h]
    exact (fun (g : Pres RR _) => g s) (by repeat' rpr_step) 
  · simp only [h]
    rw [get_run_eq]
    refine (fun (g : Pres RR _) => g s) ?_
    repeat' rpr_step

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engR_succ_0 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3 a4, OKr a0 a2 → Pres RR (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hok
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_1 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3, OKr a0 a2 → Pres RR (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 hok
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_2 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3, Pres RR (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_3 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2, Pres RR (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_4 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3, Pres RR (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_5 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3 a4, (retB a1 = false ∨ a1 = a0) → Pres RR (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hon
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  rcases hon with hon | hon
  · have hok : OKr .shapeChange a1 := Or.inl hon
    repeat' rpr_step
  · subst hon
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    exact pres_pure rpr_refl _

set_option maxHeartbeats 8000000 in
theorem engR_succ_6 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2, Pres RR (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_7 (n : Nat) (ih : EngR n) : (∀ a0 a1, Pres RR (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_8 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3, Pres RR (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_9 (n : Nat) (ih : EngR n) : (∀ a0, Pres RR (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engR_succ_10 (n : Nat) (ih : EngR n) : (Pres RR (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_11 (n : Nat) (ih : EngR n) : (Pres RR (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem updateShape_valR (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (s : St) :
    retB ((updateShape st p d np ns).run s).1 = false ∨ ((updateShape st p d np ns).run s).1 = st := by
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

theorem engR_succ_12 (n : Nat) (ih : EngR n) : (∀ a0, Pres RR (runNext (n+1) a0)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  cases a0 with
  | shape dir ns p np flags limit =>
    intro s
    rw [runNext.eq_def]
    show RR s ((do
      let cur ← getS p
      let new ← updateShape cur p dir np ns
      updateOrDestroy n cur new p flags limit
      return none : M (Option Upd)).run s).2
    have e1 : (getS p).run s = (s.get p, s) := rfl
    simp only [bind_run, e1]
    generalize hU : (updateShape (s.get p) p dir np ns).run s = U
    obtain ⟨r, s1⟩ := U
    have hr := updateShape_valR (s.get p) p dir np ns s
    rw [hU] at hr
    have hs1 : RR s s1 := by have := rpr_updateShape (s.get p) p dir np ns s; rw [hU] at this; exact this
    exact rpr_trans _ _ _ hs1 (rpr_trans _ _ _ (h5 _ _ _ _ _ hr s1) (rpr_refl _))
  | simple p src =>
    rw [runNext.eq_def]; dsimp (config := {zeta := false}) only
    repeat' rpr_step
  | multi src blk rest =>
    cases rest <;> (rw [runNext.eq_def]; dsimp (config := {zeta := false}) only; repeat' rpr_step)

set_option maxHeartbeats 8000000 in
theorem engR_succ_13 (n : Nat) (ih : EngR n) : (∀ a0 a1, Pres RR (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

set_option maxHeartbeats 8000000 in
theorem engR_succ_14 (n : Nat) (ih : EngR n) : (∀ a0 a1, Pres RR (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engR_succ_15 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3, Pres RR (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpr_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engR_succ_16 (n : Nat) (ih : EngR n) : (∀ a0 a1 a2 a3, Pres RR (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rpr_trans _ _ _ ?_ (mbRest_rpr n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RR t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rpr_refl t | exact h0 _ _ _ _ _ (Or.inl rfl) t
  · exact rpr_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engR_succ_19 (n : Nat) (_ih : EngR n) : True := trivial

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rpr_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RR (A s f)) (hB : Pres RR B) :
    Pres RR (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engR_succ_17 (n : Nat) (ih : EngR n) : (∀ a0, Pres RR (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rpr_trans (rpr_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rpr_refl _)
  refine pres_bind rpr_trans (rpr_beSet _ _) (fun _ => ?_)
  refine pres_bind rpr_trans (rpr_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rpr_trans (rpr_beSet _ _) (fun _ => ?_)
  refine pres_bind rpr_trans (rpr_getS _) (fun x => ?_)
  refine rpr_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rpr_refl _)
  show Pres RR (if be.source = true then _ else _)
  by_cases hsrc : be.source = true
  · rw [if_pos hsrc]
    intro t
    show RR t ((pres_dummy_idR (do discard (setBlock n (if be.source = true then .finalTick else .finalTickPlace) be.pos BS.air 3 512); addAndRun n (.simple be.pos BS.air.btype))).run t).2
    exact pres_bind rpr_trans (pres_discard (h0 _ _ _ _ _ (Or.inl rfl))) (fun _ => h9 _) t
  · rw [if_neg hsrc]
    exact pres_bind rpr_trans (rpr_updateFromNeighbourShapes _ _) (fun _ => pres_bind rpr_trans
      (pres_discard (h0 _ _ _ _ _ (Or.inr (by simp [hsrc])))) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem engR_succ_18 (n : Nat) (_ih : EngR n) : True := trivial

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engR_succ (n : Nat) (ih : EngR n) : EngR (n+1) :=
  ⟨engR_succ_0 n ih, engR_succ_1 n ih, engR_succ_2 n ih, engR_succ_3 n ih, engR_succ_4 n ih, engR_succ_5 n ih, engR_succ_6 n ih, engR_succ_7 n ih, engR_succ_8 n ih, engR_succ_9 n ih, engR_succ_10 n ih, engR_succ_11 n ih, engR_succ_12 n ih, engR_succ_13 n ih, engR_succ_14 n ih, engR_succ_15 n ih, engR_succ_16 n ih, engR_succ_17 n ih, engR_succ_18 n ih, engR_succ_19 n ih⟩

theorem engR (n : Nat) : EngR n := by
  induction n with
  | zero => exact engR_zero
  | succ n ih => exact engR_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem ph2_rpr (n : Nat) : Pres RR (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rpr_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RR (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engR k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | rpr_mv)

theorem rr_phase2 (n : Nat) (s : St) : RR s (ph2 n s) := ph2_rpr n s
theorem rr_triggerEvent (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) :
    RR s ((triggerEvent k st p b0 b1).run s).2 :=
  (engR k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

end UM.Speed


#print axioms UM.Speed.rr_phase2

#print axioms UM.Speed.rr_phase2
