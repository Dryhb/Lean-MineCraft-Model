import UM.Speed.InvEmit

/-! UM.Speed.InvSticky : no new slime / honey cell appears during the block-event phase without a 0-tick
    placement (copy of InvRet / InvEmit with the predicate "slime or honey"). Slime is never toggled, and shape
    updates never turn a block into slime. -/
namespace UM.Speed
open UM UM.Speed.X

@[reducible] def pres_dummy_idSk {α} (x : α) : α := x

def stkB : BS → Bool
  | .slime | .honey => true
  | _ => false

/-- allowed writes in the event phase: a non-emitter, or a 0-tick placement. -/
def OKsk (site : Site) (st : BS) : Prop := stkB st = false ∨ site = .finalTickPlace

def RSk (a b : St) : Prop :=
  (∃ new, b.log = new ++ a.log) ∧ ∀ p, stkB (b.world p) = true → stkB (a.world p) = true ∨ zeroTicks b ≠ zeroTicks a

theorem zt_appSk (new l : List Change) : zeroTicks { world := fun _ => .air, log := new ++ l } =
    (new.filter Change.isZeroTick).length + (l.filter Change.isZeroTick).length := by
  simp [zeroTicks, List.filter_append]

theorem zt_extSk {a b : St} (h : ∃ new, b.log = new ++ a.log) : zeroTicks a ≤ zeroTicks b := by
  obtain ⟨new, h⟩ := h
  unfold zeroTicks; rw [h, List.filter_append, List.length_append]; omega

theorem rsk_refl (s : St) : RSk s s := ⟨⟨[], rfl⟩, fun p h => Or.inl h⟩
theorem rsk_trans (a b c : St) : RSk a b → RSk b c → RSk a c := fun h k =>
  ⟨by obtain ⟨n1, e1⟩ := h.1; obtain ⟨n2, e2⟩ := k.1; exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc]⟩,
   fun p hp => by
     have z1 := zt_extSk h.1; have z2 := zt_extSk k.1
     rcases k.2 p hp with hb | hb
     · rcases h.2 p hb with ha | ha
       · exact Or.inl ha
       · exact Or.inr (by omega)
     · exact Or.inr (by omega)⟩

/-- world and log unchanged. -/
theorem rsk_same {s s' : St} (h : s'.world = s.world) (hl : s'.log = s.log) : RSk s s' :=
  ⟨⟨[], by rw [hl]; rfl⟩, fun p hp => by rw [h] at hp; exact Or.inl hp⟩

theorem rsk_logcons {s s' : St} (h : s'.world = s.world) (c : Change) (hl : s'.log = c :: s.log) : RSk s s' :=
  ⟨⟨[c], by rw [hl]; rfl⟩, fun p hp => by rw [h] at hp; exact Or.inl hp⟩

theorem rsk_beSet (id : Nat) (f : BE → BE) : Pres RSk (beSet id f) := fun s => rsk_same rfl rfl

theorem rsk_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RSk (newBE p c m d e sc) := by
  intro s
  rw [show ((newBE p c m d e sc).run s).2 = ((newBE p c m d e sc).run s).2 from rfl, newBE_run]
  exact rsk_logcons rfl _ rfl

theorem rsk_getS (p : Pos) : Pres RSk (getS p) := fun s => rsk_refl s
theorem rsk_beOf (id : Nat) : Pres RSk (beOf id) := fun s => rsk_refl s

theorem rsk_setOos (r : String) : Pres RSk (setOos r) := by
  intro s; unfold setOos; show RSk s (if s.oos.isNone then _ else s)
  split
  · exact rsk_same rfl rfl
  · exact rsk_refl s

theorem rsk_scheduleTick (a b c) : Pres RSk (scheduleTick a b c) := fun s => rsk_logcons rfl _ rfl
theorem rsk_blockEvent (a) : Pres RSk (blockEvent a) := fun s => rsk_logcons rfl _ rfl

theorem rsk_writeCell (site p old new) (h : OKsk site new) : Pres RSk (writeCell site p old new) := by
  intro s
  refine ⟨⟨[.write p old new site], rfl⟩, fun q hq => ?_⟩
  show stkB (s.world q) = true ∨ zeroTicks _ ≠ zeroTicks s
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
macro "rsk_mv" : tactic => `(tactic| first
  | with_reducible exact rsk_getS _
  | with_reducible exact rsk_beOf _
  | with_reducible exact rsk_setOos _
  | with_reducible exact rsk_beSet _ _ 
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rsk_refl _
  | with_reducible exact pres_get rsk_refl
  | with_reducible refine pres_bind rsk_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rsk_refl rsk_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rsk_refl rsk_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rsk_refl rsk_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rsk_same rfl rfl | (split <;> exact rsk_same rfl rfl))
  | dsimp only
  | split)

theorem rsk_getBE (p) : Pres RSk (getBE p) := by
  unfold getBE; repeat' rsk_mv
theorem rsk_removeTicker (p) : Pres RSk (removeTicker p) := by
  intro s; unfold removeTicker; show RSk s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rsk_same rfl rfl
theorem rsk_removeBlockEntity (p) : Pres RSk (removeBlockEntity p) := by
  have := rsk_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | rsk_mv)
theorem rsk_updateTicker (id) : Pres RSk (updateTicker id) := by
  have := rsk_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | rsk_mv)
theorem rsk_setBlockEntity (id) : Pres RSk (setBlockEntity id) := by
  have := rsk_updateTicker id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | rsk_mv)

end UM.Speed

namespace UM.Speed
open UM UM.Speed.X

def EngSk (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, OKsk a0 a2 → Pres RSk (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, OKsk a0 a2 → Pres RSk (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RSk (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RSk (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RSk (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, (stkB a1 = false ∨ a1 = a0) → Pres RSk (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RSk (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RSk (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RSk (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RSk (addAndRun n a0)) ∧
    (Pres RSk (runUpdates n)) ∧
    (Pres RSk (innerRun n)) ∧
    (∀ a0, Pres RSk (runNext n a0)) ∧
    (∀ a0 a1, Pres RSk (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RSk (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RSk (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RSk (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RSk (beFinalTick n a0)) ∧
    True ∧
    True

theorem rsk_outOfFuel {α} [Inhabited α] : Pres RSk (outOfFuel : M α) :=
  pres_bind rsk_trans (rsk_setOos _) (fun _ => pres_pure rsk_refl _)

theorem engSk_zero : EngSk 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4 _; rw [setBlock.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2 a3 _; rw [chunkSet.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2 a3 a4 _; rw [updateOrDestroy.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rsk_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rsk_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rsk_outOfFuel
  · rw [runUpdates.eq_1]; exact rsk_outOfFuel
  · rw [innerRun.eq_1]; exact rsk_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rsk_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rsk_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rsk_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rsk_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rsk_outOfFuel
  · trivial
  · trivial

theorem rsk_playNote (st p) : Pres RSk (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rsk_blockEvent _ | rsk_mv)
theorem rsk_updateShape (st p d np ns) : Pres RSk (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rsk_scheduleTick _ _ _ | rsk_mv)
theorem rsk_updateFromNeighbourShapes (st p) : Pres RSk (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rsk_refl rsk_trans _ _ (fun _ _ =>
    pres_bind rsk_trans (pres_bind rsk_trans (pres_get rsk_refl) (fun _ => pres_pure rsk_refl _))
      (fun _ => rsk_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rsk_step" : tactic => `(tactic| first
  | with_reducible exact rsk_playNote _ _
  | with_reducible exact rsk_updateFromNeighbourShapes _ _
  | with_reducible exact rsk_updateShape _ _ _ _ _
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
  | with_reducible exact rsk_scheduleTick _ _ _
  | with_reducible exact rsk_blockEvent _
  | ((with_reducible refine rsk_writeCell _ _ _ _ ?_); assumption)
  | with_reducible exact rsk_getBE _
  | with_reducible exact rsk_removeBlockEntity _
  | with_reducible exact rsk_setBlockEntity _
  | with_reducible exact rsk_updateTicker _
  | exact rsk_newBE _ _ _ _ _ _
  | rsk_mv)


end UM.Speed

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X


set_option maxHeartbeats 8000000 in
theorem mbRest_rsk (n : Nat) (ih : EngSk n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RSk (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RSk _) => g s) (by repeat' rsk_step) 
  · simp only [h]
    exact (fun (g : Pres RSk _) => g s) (by repeat' rsk_step) 
  · simp only [h]
    rw [get_run_eq]
    refine (fun (g : Pres RSk _) => g s) ?_
    repeat' rsk_step

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engSk_succ_0 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3 a4, OKsk a0 a2 → Pres RSk (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hok
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_1 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3, OKsk a0 a2 → Pres RSk (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 hok
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_2 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3, Pres RSk (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_3 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2, Pres RSk (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_4 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3, Pres RSk (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_5 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3 a4, (stkB a1 = false ∨ a1 = a0) → Pres RSk (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hon
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  rcases hon with hon | hon
  · have hok : OKsk .shapeChange a1 := Or.inl hon
    repeat' rsk_step
  · subst hon
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    exact pres_pure rsk_refl _

set_option maxHeartbeats 8000000 in
theorem engSk_succ_6 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2, Pres RSk (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_7 (n : Nat) (ih : EngSk n) : (∀ a0 a1, Pres RSk (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_8 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3, Pres RSk (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_9 (n : Nat) (ih : EngSk n) : (∀ a0, Pres RSk (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engSk_succ_10 (n : Nat) (ih : EngSk n) : (Pres RSk (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_11 (n : Nat) (ih : EngSk n) : (Pres RSk (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem updateShape_valSk (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (s : St) :
    stkB ((updateShape st p d np ns).run s).1 = false ∨ ((updateShape st p d np ns).run s).1 = st := by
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

theorem engSk_succ_12 (n : Nat) (ih : EngSk n) : (∀ a0, Pres RSk (runNext (n+1) a0)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  cases a0 with
  | shape dir ns p np flags limit =>
    intro s
    rw [runNext.eq_def]
    show RSk s ((do
      let cur ← getS p
      let new ← updateShape cur p dir np ns
      updateOrDestroy n cur new p flags limit
      return none : M (Option Upd)).run s).2
    have e1 : (getS p).run s = (s.get p, s) := rfl
    simp only [bind_run, e1]
    generalize hU : (updateShape (s.get p) p dir np ns).run s = U
    obtain ⟨r, s1⟩ := U
    have hr := updateShape_valSk (s.get p) p dir np ns s
    rw [hU] at hr
    have hs1 : RSk s s1 := by have := rsk_updateShape (s.get p) p dir np ns s; rw [hU] at this; exact this
    exact rsk_trans _ _ _ hs1 (rsk_trans _ _ _ (h5 _ _ _ _ _ hr s1) (rsk_refl _))
  | simple p src =>
    rw [runNext.eq_def]; dsimp (config := {zeta := false}) only
    repeat' rsk_step
  | multi src blk rest =>
    cases rest <;> (rw [runNext.eq_def]; dsimp (config := {zeta := false}) only; repeat' rsk_step)

set_option maxHeartbeats 8000000 in
theorem engSk_succ_13 (n : Nat) (ih : EngSk n) : (∀ a0 a1, Pres RSk (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

set_option maxHeartbeats 8000000 in
theorem engSk_succ_14 (n : Nat) (ih : EngSk n) : (∀ a0 a1, Pres RSk (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engSk_succ_15 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3, Pres RSk (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rsk_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engSk_succ_16 (n : Nat) (ih : EngSk n) : (∀ a0 a1 a2 a3, Pres RSk (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rsk_trans _ _ _ ?_ (mbRest_rsk n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RSk t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rsk_refl t | exact h0 _ _ _ _ _ (Or.inl rfl) t
  · exact rsk_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engSk_succ_19 (n : Nat) (_ih : EngSk n) : True := trivial

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rsk_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RSk (A s f)) (hB : Pres RSk B) :
    Pres RSk (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engSk_succ_17 (n : Nat) (ih : EngSk n) : (∀ a0, Pres RSk (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rsk_trans (rsk_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rsk_refl _)
  refine pres_bind rsk_trans (rsk_beSet _ _) (fun _ => ?_)
  refine pres_bind rsk_trans (rsk_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rsk_trans (rsk_beSet _ _) (fun _ => ?_)
  refine pres_bind rsk_trans (rsk_getS _) (fun x => ?_)
  refine rsk_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rsk_refl _)
  show Pres RSk (if be.source = true then _ else _)
  by_cases hsrc : be.source = true
  · rw [if_pos hsrc]
    intro t
    show RSk t ((pres_dummy_idSk (do discard (setBlock n (if be.source = true then .finalTick else .finalTickPlace) be.pos BS.air 3 512); addAndRun n (.simple be.pos BS.air.btype))).run t).2
    exact pres_bind rsk_trans (pres_discard (h0 _ _ _ _ _ (Or.inl rfl))) (fun _ => h9 _) t
  · rw [if_neg hsrc]
    exact pres_bind rsk_trans (rsk_updateFromNeighbourShapes _ _) (fun _ => pres_bind rsk_trans
      (pres_discard (h0 _ _ _ _ _ (Or.inr (by simp [hsrc])))) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem engSk_succ_18 (n : Nat) (_ih : EngSk n) : True := trivial

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engSk_succ (n : Nat) (ih : EngSk n) : EngSk (n+1) :=
  ⟨engSk_succ_0 n ih, engSk_succ_1 n ih, engSk_succ_2 n ih, engSk_succ_3 n ih, engSk_succ_4 n ih, engSk_succ_5 n ih, engSk_succ_6 n ih, engSk_succ_7 n ih, engSk_succ_8 n ih, engSk_succ_9 n ih, engSk_succ_10 n ih, engSk_succ_11 n ih, engSk_succ_12 n ih, engSk_succ_13 n ih, engSk_succ_14 n ih, engSk_succ_15 n ih, engSk_succ_16 n ih, engSk_succ_17 n ih, engSk_succ_18 n ih, engSk_succ_19 n ih⟩

theorem engSk (n : Nat) : EngSk n := by
  induction n with
  | zero => exact engSk_zero
  | succ n ih => exact engSk_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem ph2_rsk (n : Nat) : Pres RSk (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rsk_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RSk (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engSk k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | rsk_mv)

theorem rsk_phase2 (n : Nat) (s : St) : RSk s (ph2 n s) := ph2_rsk n s
theorem rsk_triggerEvent (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) :
    RSk s ((triggerEvent k st p b0 b1).run s).2 :=
  (engSk k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

end UM.Speed


#print axioms UM.Speed.rsk_phase2

#print axioms UM.Speed.rsk_phase2
