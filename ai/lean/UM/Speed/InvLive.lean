import UM.Speed.InvRet

/-! UM.Speed.InvLive : a removed block entity is never revived and `hasLevel` never changes, for every block entity
    that exists at the start of a run (the only revival, `setBlockEntity` right after `newBE`, acts on the fresh one).
    Template: InvSlimeB. -/
namespace UM.Speed
open UM UM.Speed.X

abbrev LB (b c : BE) : Prop := (b.removed = true → c.removed = true) ∧ c.hasLevel = b.hasLevel

theorem lb_refl (b : BE) : LB b b := ⟨fun h => h, rfl⟩
theorem lb_trans {a b c : BE} (h : LB a b) (k : LB b c) : LB a c := ⟨fun x => k.1 (h.1 x), k.2.trans h.2⟩

def RLv (a b : St) : Prop := a.bes.size ≤ b.bes.size ∧ ∀ i, i < a.bes.size → LB (a.bes[i]!) (b.bes[i]!)

theorem rlv_refl (s : St) : RLv s s := ⟨Nat.le_refl _, fun i _ => lb_refl _⟩
theorem rlv_trans (a b c : St) : RLv a b → RLv b c → RLv a c := fun h k =>
  ⟨Nat.le_trans h.1 k.1, fun i hi => lb_trans (h.2 i hi) (k.2 i (Nat.lt_of_lt_of_le hi h.1))⟩
theorem rlv_same {s s' : St} (h : s'.bes = s.bes) : RLv s s' := by
  exact ⟨by rw [h]; exact Nat.le_refl _, fun i _ => by rw [h]; exact lb_refl _⟩

theorem rlv_beSet (id : Nat) (f : BE → BE) (hf : ∀ b, LB b (f b)) : Pres RLv (beSet id f) := by
  intro s
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e]
  refine ⟨by simp only [Array.size_modify]; exact Nat.le_refl _, fun j hj => ?_⟩
  rcases modify_cases s.bes id j f with h | ⟨_, h⟩
  · show LB _ ((s.bes.modify id f)[j]! : BE)
    rw [h]; exact lb_refl _
  · show LB _ ((s.bes.modify id f)[j]! : BE)
    rw [h]; exact hf _

theorem rlv_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RLv (newBE p c m d e sc) := by
  intro s
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [show ((newBE p c m d e sc).run s).2 = ((newBE p c m d e sc).run s).2 from rfl, newBE_run]
  rw [e1]
  refine ⟨by simp only [Array.size_push]; omega, fun j hj => ?_⟩
  show LB _ ((s.bes.push (nbe p c m d e sc))[j]! : BE)
  rw [bes_push_get _ _ _ hj]; exact lb_refl _

/-- RLv except at the index `id`. -/
def RLx (id : Nat) (a b : St) : Prop := a.bes.size ≤ b.bes.size ∧ ∀ i, i < a.bes.size → i ≠ id → LB (a.bes[i]!) (b.bes[i]!)

theorem rlx_refl (id) (s : St) : RLx id s s := ⟨Nat.le_refl _, fun i _ _ => lb_refl _⟩
theorem rlx_trans (id) (a b c : St) : RLx id a b → RLx id b c → RLx id a c := fun h k =>
  ⟨Nat.le_trans h.1 k.1, fun i hi hne => lb_trans (h.2 i hi hne) (k.2 i (Nat.lt_of_lt_of_le hi h.1) hne)⟩
theorem rlx_same (id) {s s' : St} (h : s'.bes = s.bes) : RLx id s s' :=
  ⟨by rw [h]; exact Nat.le_refl _, fun i _ _ => by rw [h]; exact lb_refl _⟩

theorem rlx_beSet (id j : Nat) (f : BE → BE) (hf : j = id ∨ ∀ b, LB b (f b)) : Pres (RLx id) (beSet j f) := by
  intro s
  have e : ((beSet j f).run s).2 = { s with bes := s.bes.modify j f } := by msimp [beSet]
  rw [e]
  refine ⟨by simp only [Array.size_modify]; exact Nat.le_refl _, fun i hi hne => ?_⟩
  rcases modify_cases s.bes j i f with h | ⟨_, h⟩
  · show LB _ ((s.bes.modify j f)[i]! : BE)
    rw [h]; exact lb_refl _
  · show LB _ ((s.bes.modify j f)[i]! : BE)
    rw [h]
    rcases hf with hf | hf
    · have : (s.bes.modify j f)[i]! = f s.bes[i]! := h
      rw [bes_modify_get] at this
      by_cases hji : j = i
      · exact absurd (hji ▸ hf) hne
      · simp [hji] at this; rw [← this]; exact lb_refl _
    · exact hf _

theorem rlx_setBlockEntity (id : Nat) : Pres (RLx id) (setBlockEntity id) := by
  have hU : Pres (RLx id) (updateTicker id) := by
    have hrt : ∀ p, Pres (RLx id) (removeTicker p) := fun p s => by
      unfold removeTicker; show RLx id s (match s.tickerAt p with | none => s | some w => _)
      split <;> exact rlx_same id rfl
    unfold updateTicker
    repeat' (first | with_reducible exact hrt _ | with_reducible exact pres_get (rlx_refl id) | with_reducible refine pres_bind (rlx_trans id) ?_ (fun _ => ?_) | with_reducible exact pres_pure (rlx_refl id) _ | (refine pres_modify (fun s => ?_); exact rlx_same id rfl) | dsimp only | split)
  unfold setBlockEntity
  repeat' (first | with_reducible exact hU | exact rlx_beSet _ _ _ (Or.inl rfl) | exact rlx_beSet _ _ _ (Or.inr (fun _ => ⟨fun _ => rfl, rfl⟩)) | with_reducible exact pres_get (rlx_refl id) | with_reducible refine pres_bind (rlx_trans id) ?_ (fun _ => ?_) | with_reducible exact pres_pure (rlx_refl id) _ | with_reducible refine pres_ite ?_ ?_ | (refine pres_modify (fun s => ?_); exact rlx_same id rfl) | dsimp only | split)

/-- `newBE` followed by `setBlockEntity` of the fresh block entity. -/
theorem rlv_newSet {α} (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (k : Nat → M α)
    (hk : ∀ id, Pres RLv (k id)) :
    Pres RLv (newBE p c m d e sc >>= fun id => setBlockEntity id >>= fun _ => k id) := by
  intro s
  have e1 := newBE_run p c m d e sc s
  show RLv s ((k ((newBE p c m d e sc).run s).1).run ((setBlockEntity ((newBE p c m d e sc).run s).1).run ((newBE p c m d e sc).run s).2).2).2
  rw [e1]
  dsimp only
  generalize hs1 : ({ s with bes := s.bes.push (nbe p c m d e sc), log := .newBE s.bes.size :: s.log } : St) = s1
  have h1 := rlv_newBE p c m d e sc s
  rw [show ((newBE p c m d e sc).run s).2 = s1 by rw [e1, hs1]] at h1
  have h2 := rlx_setBlockEntity s.bes.size s1
  have h12 : RLv s ((setBlockEntity s.bes.size).run s1).2 :=
    ⟨Nat.le_trans h1.1 h2.1, fun i hi => lb_trans (h1.2 i hi) (h2.2 i (Nat.lt_of_lt_of_le hi h1.1) (by omega))⟩
  exact rlv_trans _ _ _ h12 (hk _ _)

theorem rlv_getS (p : Pos) : Pres RLv (getS p) := fun s => rlv_refl s
theorem rlv_beOf (id : Nat) : Pres RLv (beOf id) := fun s => rlv_refl s

theorem rlv_setOos (r : String) : Pres RLv (setOos r) := by
  intro s; unfold setOos; show RLv s (if s.oos.isNone then _ else s)
  split
  · exact rlv_same rfl
  · exact rlv_refl s

theorem rlv_scheduleTick (a b c) : Pres RLv (scheduleTick a b c) := fun s => rlv_same rfl
theorem rlv_blockEvent (a) : Pres RLv (blockEvent a) := fun s => rlv_same rfl
theorem rlv_writeCell (a b c d) : Pres RLv (writeCell a b c d) := fun s => rlv_same rfl

set_option hygiene false in
macro "rlv_mv" : tactic => `(tactic| first
  | with_reducible exact rlv_getS _
  | with_reducible exact rlv_beOf _
  | with_reducible exact rlv_setOos _
  | with_reducible exact rlv_beSet _ _ (fun _ => ⟨fun h => by first | exact h | rfl, rfl⟩)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rlv_refl _
  | with_reducible exact pres_get rlv_refl
  | with_reducible refine pres_bind rlv_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rlv_refl rlv_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rlv_refl rlv_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rlv_refl rlv_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rlv_same rfl | (split <;> exact rlv_same rfl))
  | dsimp only
  | split)

theorem rlv_getBE (p) : Pres RLv (getBE p) := by
  unfold getBE; repeat' rlv_mv
theorem rlv_removeTicker (p) : Pres RLv (removeTicker p) := by
  intro s; unfold removeTicker; show RLv s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rlv_same rfl
theorem rlv_removeBlockEntity (p) : Pres RLv (removeBlockEntity p) := by
  have := rlv_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | rlv_mv)
theorem rlv_updateTicker (id) : Pres RLv (updateTicker id) := by
  have := rlv_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | rlv_mv)
end UM.Speed

namespace UM.Speed
open UM UM.Speed.X

def EngLv (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RLv (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RLv (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RLv (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RLv (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RLv (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RLv (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RLv (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RLv (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RLv (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RLv (addAndRun n a0)) ∧
    (Pres RLv (runUpdates n)) ∧
    (Pres RLv (innerRun n)) ∧
    (∀ a0, Pres RLv (runNext n a0)) ∧
    (∀ a0 a1, Pres RLv (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RLv (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RLv (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RLv (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RLv (beFinalTick n a0)) ∧
    (∀ a0, Pres RLv (beTick n a0)) ∧
    (∀ a0 a1, Pres RLv (blockTick n a0 a1))

theorem rlv_outOfFuel {α} [Inhabited α] : Pres RLv (outOfFuel : M α) :=
  pres_bind rlv_trans (rlv_setOos _) (fun _ => pres_pure rlv_refl _)

theorem engLv_zero : EngLv 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rlv_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rlv_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rlv_outOfFuel
  · rw [runUpdates.eq_1]; exact rlv_outOfFuel
  · rw [innerRun.eq_1]; exact rlv_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rlv_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rlv_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rlv_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rlv_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rlv_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rlv_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rlv_outOfFuel

theorem rlv_playNote (st p) : Pres RLv (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rlv_blockEvent _ | rlv_mv)
theorem rlv_updateShape (st p d np ns) : Pres RLv (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rlv_scheduleTick _ _ _ | rlv_mv)
theorem rlv_updateFromNeighbourShapes (st p) : Pres RLv (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rlv_refl rlv_trans _ _ (fun _ _ =>
    pres_bind rlv_trans (pres_bind rlv_trans (pres_get rlv_refl) (fun _ => pres_pure rlv_refl _))
      (fun _ => rlv_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rlv_step" : tactic => `(tactic| first
  | with_reducible exact rlv_playNote _ _
  | with_reducible exact rlv_updateFromNeighbourShapes _ _
  | with_reducible exact rlv_updateShape _ _ _ _ _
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
  | with_reducible exact rlv_scheduleTick _ _ _
  | with_reducible exact rlv_blockEvent _
  | with_reducible exact rlv_writeCell _ _ _ _
  | with_reducible exact rlv_getBE _
  | with_reducible exact rlv_removeBlockEntity _
  | with_reducible exact rlv_updateTicker _
  | with_reducible refine rlv_newSet _ _ _ _ _ _ _ (fun _ => ?_)
  | exact rlv_newBE _ _ _ _ _ _
  | rlv_mv)


end UM.Speed

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X


set_option maxHeartbeats 8000000 in
theorem mbRest_rlv (n : Nat) (ih : EngLv n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RLv (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RLv _) => g s) (by repeat' rlv_step) 
  · simp only [h]
    exact (fun (g : Pres RLv _) => g s) (by repeat' rlv_step) 
  · simp only [h]
    rw [get_run_eq]
    refine (fun (g : Pres RLv _) => g s) ?_
    repeat' rlv_step

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engLv_succ_0 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3 a4, Pres RLv (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_1 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3, Pres RLv (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_2 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3, Pres RLv (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_3 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2, Pres RLv (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_4 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3, Pres RLv (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_5 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3 a4, Pres RLv (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_6 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2, Pres RLv (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_7 (n : Nat) (ih : EngLv n) : (∀ a0 a1, Pres RLv (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_8 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3, Pres RLv (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_9 (n : Nat) (ih : EngLv n) : (∀ a0, Pres RLv (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engLv_succ_10 (n : Nat) (ih : EngLv n) : (Pres RLv (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_11 (n : Nat) (ih : EngLv n) : (Pres RLv (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_12 (n : Nat) (ih : EngLv n) : (∀ a0, Pres RLv (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_13 (n : Nat) (ih : EngLv n) : (∀ a0 a1, Pres RLv (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

set_option maxHeartbeats 8000000 in
theorem engLv_succ_14 (n : Nat) (ih : EngLv n) : (∀ a0 a1, Pres RLv (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engLv_succ_15 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3, Pres RLv (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engLv_succ_16 (n : Nat) (ih : EngLv n) : (∀ a0 a1 a2 a3, Pres RLv (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rlv_trans _ _ _ ?_ (mbRest_rlv n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RLv t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rlv_refl t | exact h0 _ _ _ _ _ t
  · exact rlv_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engLv_succ_19 (n : Nat) (ih : EngLv n) : (∀ a0 a1, Pres RLv (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rlv_step

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rlv_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RLv (A s f)) (hB : Pres RLv B) :
    Pres RLv (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engLv_succ_17 (n : Nat) (ih : EngLv n) : (∀ a0, Pres RLv (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rlv_trans (rlv_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rlv_refl _)
  refine pres_bind rlv_trans (rlv_beSet _ _ (fun _ => ⟨fun h => by first | exact h | rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rlv_trans (rlv_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rlv_trans (rlv_beSet _ _ (fun _ => ⟨fun h => by first | exact h | rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rlv_trans (rlv_getS _) (fun x => ?_)
  refine rlv_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rlv_refl _)
  show Pres RLv (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · exact pres_bind rlv_trans (pres_pure rlv_refl _) (fun _ => pres_bind rlv_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact pres_bind rlv_trans (rlv_updateFromNeighbourShapes _ _) (fun _ => pres_bind rlv_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rlv_match_mv {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RLv (A s f)) (hB : Pres RLv B) :
    Pres RLv (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engLv_succ_18 (n : Nat) (ih : EngLv n) : (∀ a0, Pres RLv (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  refine pres_bind rlv_trans (pres_get rlv_refl) (fun s0 => ?_)
  refine pres_bind rlv_trans (rlv_beSet _ _ (fun _ => ⟨fun h => by first | exact h | rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rlv_trans (rlv_beOf _) (fun be => ?_)
  refine pres_ite ?_ (rlv_beSet _ _ (fun _ => ⟨fun h => by first | exact h | rfl, rfl⟩))
  refine pres_bind rlv_trans (rlv_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rlv_trans (rlv_beSet _ _ (fun _ => ⟨fun h => by first | exact h | rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rlv_trans (rlv_getS _) (fun x => ?_)
  refine rlv_match_mv x _ _ (fun _ _ => ?_) (pres_pure rlv_refl _)
  refine pres_bind rlv_trans (rlv_updateFromNeighbourShapes _ _) (fun ns => ?_)
  refine pres_ite ?_ ?_
  · exact pres_bind rlv_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h5 _ _ _ _ _)
  · exact pres_bind rlv_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _)

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engLv_succ (n : Nat) (ih : EngLv n) : EngLv (n+1) :=
  ⟨engLv_succ_0 n ih, engLv_succ_1 n ih, engLv_succ_2 n ih, engLv_succ_3 n ih, engLv_succ_4 n ih, engLv_succ_5 n ih, engLv_succ_6 n ih, engLv_succ_7 n ih, engLv_succ_8 n ih, engLv_succ_9 n ih, engLv_succ_10 n ih, engLv_succ_11 n ih, engLv_succ_12 n ih, engLv_succ_13 n ih, engLv_succ_14 n ih, engLv_succ_15 n ih, engLv_succ_16 n ih, engLv_succ_17 n ih, engLv_succ_18 n ih, engLv_succ_19 n ih⟩

theorem engLv (n : Nat) : EngLv n := by
  induction n with
  | zero => exact engLv_zero
  | succ n ih => exact engLv_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem rlv_boundTick (n id : Nat) : Pres RLv (boundTick n id) := by
  have hb : ∀ a0, Pres RLv (beTick n a0) := fun a0 => (engLv n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | rlv_mv)

theorem rlv_tbody (n w kept) : Pres RLv (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rlv_boundTick n _ | rlv_mv)

theorem ph1_rlv (n : Nat) : Pres RLv (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RLv (blockTick n a0 a1) := fun a0 a1 =>
    (engLv n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | rlv_mv)

theorem ph2_rlv (n : Nat) : Pres RLv (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rlv_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RLv (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engLv k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | rlv_mv)

theorem ph3_rlv (n : Nat) : Pres RLv (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rlv_refl rlv_trans l ([] : List Nat) (f := tbody n) (fun w k => rlv_tbody n w k)
  repeat' (first | with_reducible exact this _ | rlv_mv)



theorem rlv_ph1' (n : Nat) (s : St) : RLv s (ph1 n s) := ph1_rlv n s
theorem rlv_phase2' (n : Nat) (s : St) : RLv s (ph2 n s) := ph2_rlv n s
theorem rlv_ph3' (n : Nat) (s : St) : RLv s (ph3 n s) := ph3_rlv n s
theorem rlv_triggerEvent' (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) :
    RLv s ((triggerEvent k st p b0 b1).run s).2 :=
  (engLv k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

end UM.Speed

#print axioms UM.Speed.rlv_phase2'
#print axioms UM.Speed.rlv_triggerEvent'
