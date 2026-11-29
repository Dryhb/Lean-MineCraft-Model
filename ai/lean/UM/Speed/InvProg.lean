import UM.Speed.InvSlimeB

/-! UM.Speed.InvProg : during block ticks (phase 1) and block events (phase 2) the progress counters of block
    entities are frozen, except that `beFinalTick` sets both progress and progressO to 2; block entities created
    in these phases start at (0, 0). (Only `beTick`, run in phase 3, advances progress.) Template: InvSlimeB. -/
namespace UM.Speed
open UM UM.Speed.X

/-- progress / progressO unchanged, or both set to 2 (finalTick). -/
abbrev PG (b c : BE) : Prop := (c.progress = b.progress ∧ c.progressO = b.progressO) ∨ (c.progress = 2 ∧ c.progressO = 2)
/-- a block entity created during the run: fresh (0, 0) or finalTicked (2, 2). -/
abbrev NB (c : BE) : Prop := (c.progress = 0 ∧ c.progressO = 0) ∨ (c.progress = 2 ∧ c.progressO = 2)

theorem pg_refl (b : BE) : PG b b := Or.inl ⟨rfl, rfl⟩
theorem pg_trans {a b c : BE} (h : PG a b) (k : PG b c) : PG a c := by
  rcases k with ⟨k1, k2⟩ | k
  · rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨k1.trans h1, k2.trans h2⟩
    · exact Or.inr ⟨k1.trans h.1, k2.trans h.2⟩
  · exact Or.inr k
theorem nb_pg {b c : BE} (h : NB b) (k : PG b c) : NB c := by
  rcases k with ⟨k1, k2⟩ | k
  · rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨k1.trans h1, k2.trans h2⟩
    · exact Or.inr ⟨k1.trans h.1, k2.trans h.2⟩
  · exact Or.inr k

def RP (a b : St) : Prop :=
  a.bes.size ≤ b.bes.size ∧ (∀ i, i < a.bes.size → PG (a.bes[i]!) (b.bes[i]!)) ∧
  (∀ i, a.bes.size ≤ i → i < b.bes.size → NB (b.bes[i]!))

theorem rpx_refl (s : St) : RP s s := ⟨Nat.le_refl _, fun i _ => pg_refl _, fun i h1 h2 => absurd h2 (by omega)⟩
theorem rpx_trans (a b c : St) : RP a b → RP b c → RP a c := fun h k =>
  ⟨Nat.le_trans h.1 k.1, fun i hi => pg_trans (h.2.1 i hi) (k.2.1 i (Nat.lt_of_lt_of_le hi h.1)),
   fun i h1 h2 => by
     by_cases hb : i < b.bes.size
     · exact nb_pg (h.2.2 i h1 hb) (k.2.1 i hb)
     · exact k.2.2 i (by omega) h2⟩

theorem rpx_same {s s' : St} (h : s'.bes = s.bes) : RP s s' := by
  refine ⟨by rw [h]; exact Nat.le_refl _, fun i _ => by rw [h]; exact pg_refl _, fun i h1 h2 => ?_⟩
  rw [h] at h2; exact absurd h2 (by omega)

theorem rpx_beSet (id : Nat) (f : BE → BE) (hf : ∀ b, PG b (f b)) : Pres RP (beSet id f) := by
  intro s
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e]
  refine ⟨by simp only [Array.size_modify]; exact Nat.le_refl _, fun j hj => ?_, fun j h1 h2 => ?_⟩
  · rcases modify_cases s.bes id j f with h | ⟨_, h⟩
    · show PG _ ((s.bes.modify id f)[j]! : BE)
      rw [h]; exact pg_refl _
    · show PG _ ((s.bes.modify id f)[j]! : BE)
      rw [h]; exact hf _
  · simp only [Array.size_modify] at h2; exact absurd h2 (by omega)

theorem rpx_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RP (newBE p c m d e sc) := by
  intro s
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [show ((newBE p c m d e sc).run s).2 = ((newBE p c m d e sc).run s).2 from rfl, newBE_run]
  rw [e1]
  refine ⟨by simp only [Array.size_push]; omega, fun j hj => ?_, fun j h1 h2 => ?_⟩
  · show PG _ ((s.bes.push (nbe p c m d e sc))[j]! : BE)
    rw [bes_push_get _ _ _ hj]; exact pg_refl _
  · simp only [Array.size_push] at h2
    have : j = s.bes.size := by omega
    subst this
    show NB ((s.bes.push (nbe p c m d e sc))[s.bes.size]! : BE)
    rw [bes_push_last]; exact Or.inl ⟨rfl, rfl⟩

theorem rpx_getS (p : Pos) : Pres RP (getS p) := fun s => rpx_refl s
theorem rpx_beOf (id : Nat) : Pres RP (beOf id) := fun s => rpx_refl s

theorem rpx_setOos (r : String) : Pres RP (setOos r) := by
  intro s; unfold setOos; show RP s (if s.oos.isNone then _ else s)
  split
  · exact rpx_same rfl
  · exact rpx_refl s

theorem rpx_scheduleTick (a b c) : Pres RP (scheduleTick a b c) := fun s => rpx_same rfl
theorem rpx_blockEvent (a) : Pres RP (blockEvent a) := fun s => rpx_same rfl
theorem rpx_writeCell (a b c d) : Pres RP (writeCell a b c d) := fun s => rpx_same rfl

set_option hygiene false in
macro "rpx_mv" : tactic => `(tactic| first
  | with_reducible exact rpx_getS _
  | with_reducible exact rpx_beOf _
  | with_reducible exact rpx_setOos _
  | with_reducible exact rpx_beSet _ _ (fun _ => by first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rpx_refl _
  | with_reducible exact pres_get rpx_refl
  | with_reducible refine pres_bind rpx_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rpx_refl rpx_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rpx_refl rpx_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rpx_refl rpx_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rpx_same rfl | (split <;> exact rpx_same rfl))
  | dsimp only
  | split)

theorem rpx_getBE (p) : Pres RP (getBE p) := by
  unfold getBE; repeat' rpx_mv
theorem rpx_removeTicker (p) : Pres RP (removeTicker p) := by
  intro s; unfold removeTicker; show RP s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rpx_same rfl
theorem rpx_removeBlockEntity (p) : Pres RP (removeBlockEntity p) := by
  have := rpx_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | rpx_mv)
theorem rpx_updateTicker (id) : Pres RP (updateTicker id) := by
  have := rpx_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | rpx_mv)
theorem rpx_setBlockEntity (id) : Pres RP (setBlockEntity id) := by
  have := rpx_updateTicker id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | rpx_mv)

end UM.Speed

namespace UM.Speed
open UM UM.Speed.X

def EngPg (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RP (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RP (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RP (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RP (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RP (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RP (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RP (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RP (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RP (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RP (addAndRun n a0)) ∧
    (Pres RP (runUpdates n)) ∧
    (Pres RP (innerRun n)) ∧
    (∀ a0, Pres RP (runNext n a0)) ∧
    (∀ a0 a1, Pres RP (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RP (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RP (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RP (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RP (beFinalTick n a0)) ∧
    True ∧
    (∀ a0 a1, Pres RP (blockTick n a0 a1))

theorem rpx_outOfFuel {α} [Inhabited α] : Pres RP (outOfFuel : M α) :=
  pres_bind rpx_trans (rpx_setOos _) (fun _ => pres_pure rpx_refl _)

theorem engPg_zero : EngPg 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rpx_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rpx_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rpx_outOfFuel
  · rw [runUpdates.eq_1]; exact rpx_outOfFuel
  · rw [innerRun.eq_1]; exact rpx_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rpx_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rpx_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rpx_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rpx_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rpx_outOfFuel
  · trivial
  · intro a0 a1; rw [blockTick.eq_1]; exact rpx_outOfFuel

theorem rpx_playNote (st p) : Pres RP (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rpx_blockEvent _ | rpx_mv)
theorem rpx_updateShape (st p d np ns) : Pres RP (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rpx_scheduleTick _ _ _ | rpx_mv)
theorem rpx_updateFromNeighbourShapes (st p) : Pres RP (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rpx_refl rpx_trans _ _ (fun _ _ =>
    pres_bind rpx_trans (pres_bind rpx_trans (pres_get rpx_refl) (fun _ => pres_pure rpx_refl _))
      (fun _ => rpx_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rpx_step" : tactic => `(tactic| first
  | with_reducible exact rpx_playNote _ _
  | with_reducible exact rpx_updateFromNeighbourShapes _ _
  | with_reducible exact rpx_updateShape _ _ _ _ _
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
  | with_reducible exact h19 _ _
  | with_reducible exact rpx_scheduleTick _ _ _
  | with_reducible exact rpx_blockEvent _
  | with_reducible exact rpx_writeCell _ _ _ _
  | with_reducible exact rpx_getBE _
  | with_reducible exact rpx_removeBlockEntity _
  | with_reducible exact rpx_setBlockEntity _
  | with_reducible exact rpx_updateTicker _
  | exact rpx_newBE _ _ _ _ _ _
  | rpx_mv)


end UM.Speed

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X


set_option maxHeartbeats 8000000 in
theorem mbRest_rpg (n : Nat) (ih : EngPg n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RP (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RP _) => g s) (by repeat' rpx_step) 
  · simp only [h]
    exact (fun (g : Pres RP _) => g s) (by repeat' rpx_step) 
  · simp only [h]
    rw [get_run_eq]
    refine (fun (g : Pres RP _) => g s) ?_
    repeat' rpx_step

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engPg_succ_0 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3 a4, Pres RP (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_1 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3, Pres RP (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_2 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3, Pres RP (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_3 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2, Pres RP (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_4 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3, Pres RP (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_5 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3 a4, Pres RP (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_6 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2, Pres RP (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_7 (n : Nat) (ih : EngPg n) : (∀ a0 a1, Pres RP (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_8 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3, Pres RP (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_9 (n : Nat) (ih : EngPg n) : (∀ a0, Pres RP (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engPg_succ_10 (n : Nat) (ih : EngPg n) : (Pres RP (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_11 (n : Nat) (ih : EngPg n) : (Pres RP (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_12 (n : Nat) (ih : EngPg n) : (∀ a0, Pres RP (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_13 (n : Nat) (ih : EngPg n) : (∀ a0 a1, Pres RP (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

set_option maxHeartbeats 8000000 in
theorem engPg_succ_14 (n : Nat) (ih : EngPg n) : (∀ a0 a1, Pres RP (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engPg_succ_15 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3, Pres RP (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engPg_succ_16 (n : Nat) (ih : EngPg n) : (∀ a0 a1 a2 a3, Pres RP (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rpx_trans _ _ _ ?_ (mbRest_rpg n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RP t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rpx_refl t | exact h0 _ _ _ _ _ t
  · exact rpx_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engPg_succ_19 (n : Nat) (ih : EngPg n) : (∀ a0 a1, Pres RP (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rpx_step

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rpx_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RP (A s f)) (hB : Pres RP B) :
    Pres RP (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engPg_succ_17 (n : Nat) (ih : EngPg n) : (∀ a0, Pres RP (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rpx_trans (rpx_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rpx_refl _)
  refine pres_bind rpx_trans (rpx_beSet _ _ (fun _ => by first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rpx_trans (rpx_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rpx_trans (rpx_beSet _ _ (fun _ => by first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rpx_trans (rpx_getS _) (fun x => ?_)
  refine rpx_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rpx_refl _)
  show Pres RP (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · exact pres_bind rpx_trans (pres_pure rpx_refl _) (fun _ => pres_bind rpx_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact pres_bind rpx_trans (rpx_updateFromNeighbourShapes _ _) (fun _ => pres_bind rpx_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem engPg_succ_18 (n : Nat) (_ih : EngPg n) : True := trivial

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engPg_succ (n : Nat) (ih : EngPg n) : EngPg (n+1) :=
  ⟨engPg_succ_0 n ih, engPg_succ_1 n ih, engPg_succ_2 n ih, engPg_succ_3 n ih, engPg_succ_4 n ih, engPg_succ_5 n ih, engPg_succ_6 n ih, engPg_succ_7 n ih, engPg_succ_8 n ih, engPg_succ_9 n ih, engPg_succ_10 n ih, engPg_succ_11 n ih, engPg_succ_12 n ih, engPg_succ_13 n ih, engPg_succ_14 n ih, engPg_succ_15 n ih, engPg_succ_16 n ih, engPg_succ_17 n ih, engPg_succ_18 n ih, engPg_succ_19 n ih⟩

theorem engPg (n : Nat) : EngPg n := by
  induction n with
  | zero => exact engPg_zero
  | succ n ih => exact engPg_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem ph1_rpg (n : Nat) : Pres RP (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RP (blockTick n a0 a1) := fun a0 a1 =>
    (engPg n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | rpx_mv)

theorem ph2_rpg (n : Nat) : Pres RP (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rpx_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RP (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engPg k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | rpx_mv)

theorem rp_ph1 (n : Nat) (s : St) : RP s (ph1 n s) := ph1_rpg n s
theorem rp_phase2 (n : Nat) (s : St) : RP s (ph2 n s) := ph2_rpg n s
theorem rp_triggerEvent (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) :
    RP s ((triggerEvent k st p b0 b1).run s).2 :=
  (engPg k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

end UM.Speed


#print axioms UM.Speed.rp_phase2
#print axioms UM.Speed.rp_ph1
