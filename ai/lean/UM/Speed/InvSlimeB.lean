import UM.Speed.InvMove

/-! UM.Speed.InvSlimeB : BEFix. Block entities are never removed from the heap, and keep pos/moved/dir/extending/source. -/
namespace UM.Speed
open UM UM.Speed.X

/-- the immutable fields of a block entity. -/
abbrev FixB (b c : BE) : Prop := c.pos = b.pos ∧ c.moved = b.moved ∧ c.dir = b.dir ∧ c.extending = b.extending ∧ c.source = b.source

theorem fixB_refl (b : BE) : FixB b b := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem fixB_trans {a b c : BE} (h : FixB a b) (k : FixB b c) : FixB a c :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.trans h.2.2.2.2⟩

/-- BEFix relation. -/
def RB (a b : St) : Prop := a.bes.size ≤ b.bes.size ∧ ∀ i, i < a.bes.size → FixB (a.bes[i]!) (b.bes[i]!)

theorem rbx_refl (s : St) : RB s s := ⟨Nat.le_refl _, fun i _ => fixB_refl _⟩
theorem rbx_trans (a b c : St) : RB a b → RB b c → RB a c := fun h k =>
  ⟨Nat.le_trans h.1 k.1, fun i hi => fixB_trans (h.2 i hi) (k.2 i (Nat.lt_of_lt_of_le hi h.1))⟩

theorem rbx_same {s s' : St} (h : s'.bes = s.bes) : RB s s' := by
  exact ⟨by rw [h]; exact Nat.le_refl _, fun i _ => by rw [h]; exact fixB_refl _⟩

theorem rbx_beSet (id : Nat) (f : BE → BE) (hf : ∀ b, FixB b (f b)) : Pres RB (beSet id f) := by
  intro s
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e]
  refine ⟨by simp only [Array.size_modify]; exact Nat.le_refl _, fun j hj => ?_⟩
  rcases modify_cases s.bes id j f with h | ⟨_, h⟩
  · show FixB _ ((s.bes.modify id f)[j]! : BE)
    rw [h]; exact fixB_refl _
  · show FixB _ ((s.bes.modify id f)[j]! : BE)
    rw [h]; exact hf _

theorem rbx_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RB (newBE p c m d e sc) := by
  intro s
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [show ((newBE p c m d e sc).run s).2 = ((newBE p c m d e sc).run s).2 from rfl, newBE_run]
  rw [e1]
  refine ⟨by simp only [Array.size_push]; omega, fun j hj => ?_⟩
  show FixB _ ((s.bes.push (nbe p c m d e sc))[j]! : BE)
  rw [bes_push_get _ _ _ hj]; exact fixB_refl _

theorem rbx_getS (p : Pos) : Pres RB (getS p) := fun s => rbx_refl s
theorem rbx_beOf (id : Nat) : Pres RB (beOf id) := fun s => rbx_refl s

theorem rbx_setOos (r : String) : Pres RB (setOos r) := by
  intro s; unfold setOos; show RB s (if s.oos.isNone then _ else s)
  split
  · exact rbx_same rfl
  · exact rbx_refl s

theorem rbx_scheduleTick (a b c) : Pres RB (scheduleTick a b c) := fun s => rbx_same rfl
theorem rbx_blockEvent (a) : Pres RB (blockEvent a) := fun s => rbx_same rfl
theorem rbx_writeCell (a b c d) : Pres RB (writeCell a b c d) := fun s => rbx_same rfl

set_option hygiene false in
macro "rbx_mv" : tactic => `(tactic| first
  | with_reducible exact rbx_getS _
  | with_reducible exact rbx_beOf _
  | with_reducible exact rbx_setOos _
  | with_reducible exact rbx_beSet _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rbx_refl _
  | with_reducible exact pres_get rbx_refl
  | with_reducible refine pres_bind rbx_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rbx_refl rbx_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rbx_refl rbx_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rbx_refl rbx_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rbx_same rfl | (split <;> exact rbx_same rfl))
  | dsimp only
  | split)

theorem rbx_getBE (p) : Pres RB (getBE p) := by
  unfold getBE; repeat' rbx_mv
theorem rbx_removeTicker (p) : Pres RB (removeTicker p) := by
  intro s; unfold removeTicker; show RB s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rbx_same rfl
theorem rbx_removeBlockEntity (p) : Pres RB (removeBlockEntity p) := by
  have := rbx_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | rbx_mv)
theorem rbx_updateTicker (id) : Pres RB (updateTicker id) := by
  have := rbx_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | rbx_mv)
theorem rbx_setBlockEntity (id) : Pres RB (setBlockEntity id) := by
  have := rbx_updateTicker id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | rbx_mv)

end UM.Speed

namespace UM.Speed
open UM UM.Speed.X

def EngBx (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RB (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RB (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RB (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RB (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RB (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RB (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RB (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RB (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RB (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RB (addAndRun n a0)) ∧
    (Pres RB (runUpdates n)) ∧
    (Pres RB (innerRun n)) ∧
    (∀ a0, Pres RB (runNext n a0)) ∧
    (∀ a0 a1, Pres RB (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RB (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RB (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RB (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RB (beFinalTick n a0)) ∧
    (∀ a0, Pres RB (beTick n a0)) ∧
    (∀ a0 a1, Pres RB (blockTick n a0 a1))

theorem rbx_outOfFuel {α} [Inhabited α] : Pres RB (outOfFuel : M α) :=
  pres_bind rbx_trans (rbx_setOos _) (fun _ => pres_pure rbx_refl _)

theorem engBx_zero : EngBx 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rbx_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rbx_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rbx_outOfFuel
  · rw [runUpdates.eq_1]; exact rbx_outOfFuel
  · rw [innerRun.eq_1]; exact rbx_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rbx_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rbx_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rbx_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rbx_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rbx_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rbx_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rbx_outOfFuel

theorem rbx_playNote (st p) : Pres RB (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rbx_blockEvent _ | rbx_mv)
theorem rbx_updateShape (st p d np ns) : Pres RB (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rbx_scheduleTick _ _ _ | rbx_mv)
theorem rbx_updateFromNeighbourShapes (st p) : Pres RB (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rbx_refl rbx_trans _ _ (fun _ _ =>
    pres_bind rbx_trans (pres_bind rbx_trans (pres_get rbx_refl) (fun _ => pres_pure rbx_refl _))
      (fun _ => rbx_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rbx_step" : tactic => `(tactic| first
  | with_reducible exact rbx_playNote _ _
  | with_reducible exact rbx_updateFromNeighbourShapes _ _
  | with_reducible exact rbx_updateShape _ _ _ _ _
  | with_reducible exact h0 _ _ _ _ _
  | with_reducible exact h1 _ _ _ _
  | with_reducible exact h2 _ _ _ _
  | with_reducible exact h3 _ _ _
  | with_reducible exact h4 _ _ _ _
  | with_reducible exact h5 _ _ _ _ _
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
  | with_reducible exact h18 _
  | with_reducible exact h19 _ _
  | with_reducible exact rbx_scheduleTick _ _ _
  | with_reducible exact rbx_blockEvent _
  | with_reducible exact rbx_writeCell _ _ _ _
  | with_reducible exact rbx_getBE _
  | with_reducible exact rbx_removeBlockEntity _
  | with_reducible exact rbx_setBlockEntity _
  | with_reducible exact rbx_updateTicker _
  | exact rbx_newBE _ _ _ _ _ _
  | rbx_mv)


end UM.Speed

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X


set_option maxHeartbeats 8000000 in
theorem mbRest_rbx (n : Nat) (ih : EngBx n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RB (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RB _) => g s) (by repeat' rbx_step) 
  · simp only [h]
    exact (fun (g : Pres RB _) => g s) (by repeat' rbx_step) 
  · simp only [h]
    rw [get_run_eq]
    refine (fun (g : Pres RB _) => g s) ?_
    repeat' rbx_step

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engBx_succ_0 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3 a4, Pres RB (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_1 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3, Pres RB (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_2 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3, Pres RB (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_3 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2, Pres RB (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_4 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3, Pres RB (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_5 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3 a4, Pres RB (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_6 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2, Pres RB (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_7 (n : Nat) (ih : EngBx n) : (∀ a0 a1, Pres RB (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_8 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3, Pres RB (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_9 (n : Nat) (ih : EngBx n) : (∀ a0, Pres RB (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engBx_succ_10 (n : Nat) (ih : EngBx n) : (Pres RB (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_11 (n : Nat) (ih : EngBx n) : (Pres RB (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_12 (n : Nat) (ih : EngBx n) : (∀ a0, Pres RB (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_13 (n : Nat) (ih : EngBx n) : (∀ a0 a1, Pres RB (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

set_option maxHeartbeats 8000000 in
theorem engBx_succ_14 (n : Nat) (ih : EngBx n) : (∀ a0 a1, Pres RB (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engBx_succ_15 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3, Pres RB (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engBx_succ_16 (n : Nat) (ih : EngBx n) : (∀ a0 a1 a2 a3, Pres RB (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rbx_trans _ _ _ ?_ (mbRest_rbx n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RB t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rbx_refl t | exact h0 _ _ _ _ _ t
  · exact rbx_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engBx_succ_19 (n : Nat) (ih : EngBx n) : (∀ a0 a1, Pres RB (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rbx_step

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rbx_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RB (A s f)) (hB : Pres RB B) :
    Pres RB (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engBx_succ_17 (n : Nat) (ih : EngBx n) : (∀ a0, Pres RB (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rbx_trans (rbx_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rbx_refl _)
  refine pres_bind rbx_trans (rbx_beSet _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rbx_trans (rbx_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rbx_trans (rbx_beSet _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rbx_trans (rbx_getS _) (fun x => ?_)
  refine rbx_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rbx_refl _)
  show Pres RB (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · exact pres_bind rbx_trans (pres_pure rbx_refl _) (fun _ => pres_bind rbx_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact pres_bind rbx_trans (rbx_updateFromNeighbourShapes _ _) (fun _ => pres_bind rbx_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rbx_match_mv {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RB (A s f)) (hB : Pres RB B) :
    Pres RB (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engBx_succ_18 (n : Nat) (ih : EngBx n) : (∀ a0, Pres RB (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  refine pres_bind rbx_trans (pres_get rbx_refl) (fun s0 => ?_)
  refine pres_bind rbx_trans (rbx_beSet _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rbx_trans (rbx_beOf _) (fun be => ?_)
  refine pres_ite ?_ (rbx_beSet _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩))
  refine pres_bind rbx_trans (rbx_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rbx_trans (rbx_beSet _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rbx_trans (rbx_getS _) (fun x => ?_)
  refine rbx_match_mv x _ _ (fun _ _ => ?_) (pres_pure rbx_refl _)
  refine pres_bind rbx_trans (rbx_updateFromNeighbourShapes _ _) (fun ns => ?_)
  refine pres_ite ?_ ?_
  · exact pres_bind rbx_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h5 _ _ _ _ _)
  · exact pres_bind rbx_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _)

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engBx_succ (n : Nat) (ih : EngBx n) : EngBx (n+1) :=
  ⟨engBx_succ_0 n ih, engBx_succ_1 n ih, engBx_succ_2 n ih, engBx_succ_3 n ih, engBx_succ_4 n ih, engBx_succ_5 n ih, engBx_succ_6 n ih, engBx_succ_7 n ih, engBx_succ_8 n ih, engBx_succ_9 n ih, engBx_succ_10 n ih, engBx_succ_11 n ih, engBx_succ_12 n ih, engBx_succ_13 n ih, engBx_succ_14 n ih, engBx_succ_15 n ih, engBx_succ_16 n ih, engBx_succ_17 n ih, engBx_succ_18 n ih, engBx_succ_19 n ih⟩

theorem engBx (n : Nat) : EngBx n := by
  induction n with
  | zero => exact engBx_zero
  | succ n ih => exact engBx_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem rbx_boundTick (n id : Nat) : Pres RB (boundTick n id) := by
  have hb : ∀ a0, Pres RB (beTick n a0) := fun a0 => (engBx n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | rbx_mv)

theorem rbx_tbody (n w kept) : Pres RB (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rbx_boundTick n _ | rbx_mv)

theorem ph1_rbx (n : Nat) : Pres RB (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RB (blockTick n a0 a1) := fun a0 a1 =>
    (engBx n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | rbx_mv)

theorem ph2_rbx (n : Nat) : Pres RB (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rbx_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RB (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engBx k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | rbx_mv)

theorem ph3_rbx (n : Nat) : Pres RB (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rbx_refl rbx_trans l ([] : List Nat) (f := tbody n) (fun w k => rbx_tbody n w k)
  repeat' (first | with_reducible exact this _ | rbx_mv)



theorem rb_ph1 (n : Nat) (s : St) : RB s (ph1 n s) := ph1_rbx n s
theorem rb_phase2 (n : Nat) (s : St) : RB s (ph2 n s) := ph2_rbx n s
theorem rb_ph3 (n : Nat) (s : St) : RB s (ph3 n s) := ph3_rbx n s
theorem rb_triggerEvent (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) :
    RB s ((triggerEvent k st p b0 b1).run s).2 :=
  (engBx k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

end UM.Speed

#print axioms UM.Speed.rb_phase2
#print axioms UM.Speed.rb_triggerEvent
