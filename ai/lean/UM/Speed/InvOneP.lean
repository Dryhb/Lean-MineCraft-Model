import UM.Speed.InvSlimeA

/-! UM.Speed.InvOneP : with a single piston position P0, "every piston (world cell, or block carried by a block
    entity, live or dead) is at P0" is an engine invariant (`QPo P0`), provided the block events and moves come from
    the piston at P0 (true in the block-event phase: `ph2_op`). Copy of InvSlimeA with the position-dependent
    predicate `GPo P0 q b` (b is not a piston, or q = P0). -/
namespace UM.Speed
open UM UM.Speed.X

def GPo (P0 q : Pos) (b : BS) : Prop := pistonT b.btype = false ∨ q = P0

def QPo (P0 : Pos) (s : St) : Prop :=
  (∀ q, GPo P0 q (s.world q)) ∧ (∀ id, id < s.bes.size → GPo P0 (s.bes[id]! : BE).pos (s.bes[id]! : BE).moved)

def RPo (P0 : Pos) (s s' : St) : Prop := QPo P0 s → QPo P0 s'

variable {P0 : Pos}

theorem gp_np {q : Pos} {b : BS} (h : pistonT b.btype = false) : GPo P0 q b := Or.inl h
theorem gp_imp {q : Pos} {b : BS} (h : GPo P0 q b) (hp : pistonT b.btype = true) : q = P0 := by
  rcases h with h | h
  · rw [h] at hp; cases hp
  · exact h

theorem qp_be {s : St} (h : QPo P0 s) (id : Nat) : GPo P0 (s.bes[id]! : BE).pos (s.bes[id]! : BE).moved := by
  by_cases hi : id < s.bes.size
  · exact h.2 id hi
  · have : s.bes[id]! = (default : BE) := by simp [getElem!_neg, hi]
    rw [this]; exact Or.inl rfl

theorem op_refl (s : St) : RPo P0 s s := fun h => h
theorem op_trans (a b c : St) : RPo P0 a b → RPo P0 b c → RPo P0 a c := fun h k hm => k (h hm)

theorem op_same {s s' : St} (h : s'.bes = s.bes) (hw : s'.world = s.world) : RPo P0 s s' := by
  intro hq
  exact ⟨fun p => by rw [hw]; exact hq.1 p, by rw [h]; exact hq.2⟩

theorem op_beSet (id : Nat) (f : BE → BE) (hf : ∀ b, (f b).moved = b.moved ∧ (f b).pos = b.pos) :
    Pres (RPo P0) (beSet id f) := by
  intro s hq
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e]
  refine ⟨hq.1, fun j hj => ?_⟩
  simp only [Array.size_modify] at hj
  rcases modify_cases s.bes id j f with h | ⟨_, h⟩
  · show GPo P0 ((s.bes.modify id f)[j]! : BE).pos ((s.bes.modify id f)[j]! : BE).moved
    rw [h]; exact hq.2 j hj
  · show GPo P0 ((s.bes.modify id f)[j]! : BE).pos ((s.bes.modify id f)[j]! : BE).moved
    rw [h, (hf _).1, (hf _).2]; exact hq.2 j hj

theorem op_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (hm : GPo P0 p m) :
    Pres (RPo P0) (newBE p c m d e sc) := by
  intro s hq
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [newBE_run]
  rw [e1]
  refine ⟨hq.1, fun j hj => ?_⟩
  show GPo P0 ((s.bes.push (nbe p c m d e sc))[j]! : BE).pos ((s.bes.push (nbe p c m d e sc))[j]! : BE).moved
  simp only [Array.size_push] at hj
  by_cases h : j < s.bes.size
  · rw [bes_push_get _ _ _ h]; exact hq.2 j h
  · have : j = s.bes.size := by omega
    subst this; rw [bes_push_last]; exact hm

theorem op_getS (p : Pos) : Pres (RPo P0) (getS p) := fun s => op_refl s
theorem op_beOf (id : Nat) : Pres (RPo P0) (beOf id) := fun s => op_refl s

theorem op_setOos (r : String) : Pres (RPo P0) (setOos r) := by
  intro s; unfold setOos; show RPo P0 s (if s.oos.isNone then _ else s)
  split
  · exact op_same rfl rfl
  · exact op_refl s

theorem op_scheduleTick (a b c) : Pres (RPo P0) (scheduleTick a b c) := fun s => op_same rfl rfl
theorem op_blockEvent (a) : Pres (RPo P0) (blockEvent a) := fun s => op_same rfl rfl
theorem op_writeCell (site : Site) (p : Pos) (old new : BS) (h : GPo P0 p new) :
    Pres (RPo P0) (writeCell site p old new) := by
  intro s hq
  refine ⟨fun q => ?_, hq.2⟩
  show GPo P0 q (updFun s.world p new q)
  unfold updFun; split
  · rename_i hqp; subst hqp; exact h
  · exact hq.1 q

set_option hygiene false in
macro "op_mv" : tactic => `(tactic| first
  | with_reducible exact op_getS _
  | with_reducible exact op_beOf _
  | with_reducible exact op_setOos _
  | with_reducible exact op_beSet _ _ (fun _ => ⟨rfl, rfl⟩)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure op_refl _
  | with_reducible exact pres_get op_refl
  | with_reducible refine pres_bind op_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list op_refl op_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list op_refl op_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list op_refl op_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact op_same rfl rfl | (split <;> exact op_same rfl rfl))
  | dsimp only
  | split)

theorem op_updateShape (st p d np ns) : Pres (RPo P0) (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact op_scheduleTick _ _ _ | op_mv)

theorem op_bindV {α β} {V : α → Prop} {x : M α} {f : α → M β} (hx : Pres (RPo P0) x)
    (hv : ∀ s, QPo P0 s → V (x.run s).1) (hf : ∀ a, V a → Pres (RPo P0) (f a)) : Pres (RPo P0) (x >>= f) :=
  fun s hq => hf (x.run s).1 (hv s hq) (x.run s).2 (hx s hq)

/-- binding a read of a cell: the value is non-piston or the cell is P0. -/
theorem op_bindGet {β} {p : Pos} {f : BS → M β} (hf : ∀ v, GPo P0 p v → Pres (RPo P0) (f v)) :
    Pres (RPo P0) (getS p >>= f) :=
  op_bindV (V := GPo P0 p) (op_getS p) (fun s hq => hq.1 p) hf

theorem op_bindBeOf {β} {id : Nat} {f : BE → M β} (hf : ∀ be : BE, GPo P0 be.pos be.moved → Pres (RPo P0) (f be)) :
    Pres (RPo P0) (beOf id >>= f) :=
  op_bindV (V := fun be : BE => GPo P0 be.pos be.moved) (op_beOf id) (fun s hq => qp_be hq id) hf

theorem gp_updateShape (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (q : Pos) (hs : GPo P0 q st) (s : St) :
    GPo P0 q (((updateShape st p d np ns).run s).1) := by
  rcases updateShape_val st p d np ns s with h | h | ⟨i, k, pw, h⟩
  · rw [h]; exact hs
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inl rfl


theorem op_bindShape {β} {st : BS} {p : Pos} {d : Dir} {np : Pos} {ns : BS} {q : Pos} (hs : GPo P0 q st)
    {f : BS → M β} (hf : ∀ v, GPo P0 q v → Pres (RPo P0) (f v)) : Pres (RPo P0) (updateShape st p d np ns >>= f) :=
  op_bindV (V := GPo P0 q) (op_updateShape st p d np ns) (fun s _ => gp_updateShape st p d np ns q hs s) hf

theorem gp_ufns_aux (p : Pos) (l : List Dir) (q : Pos) : ∀ (acc : BS) (s : St), GPo P0 q acc →
    GPo P0 q (((l.foldlM (fun acc d => do
      let np := p.rel d
      updateShape acc p d np (← getS np)) acc : M BS).run s).1) := by
  induction l with
  | nil => intro acc s h; exact h
  | cons d l ih =>
    intro acc s h
    rw [List.foldlM_cons, bind_run]
    exact ih _ _ (gp_updateShape acc p d (p.rel d) (s.get (p.rel d)) q h s)

theorem gp_ufns (st : BS) (p q : Pos) (hs : GPo P0 q st) (s : St) :
    GPo P0 q (((updateFromNeighbourShapes st p).run s).1) :=
  gp_ufns_aux p shapeOrder q st s hs

theorem op_updateFromNeighbourShapes (st p) : Pres (RPo P0) (updateFromNeighbourShapes st p) :=
  pres_foldlM_list op_refl op_trans _ _ (fun _ _ =>
    pres_bind op_trans (pres_bind op_trans (pres_get op_refl) (fun _ => pres_pure op_refl _))
      (fun _ => op_updateShape _ _ _ _ _))

theorem op_bindUfns {β} {st : BS} {p q : Pos} (hs : GPo P0 q st) {f : BS → M β}
    (hf : ∀ v, GPo P0 q v → Pres (RPo P0) (f v)) : Pres (RPo P0) (updateFromNeighbourShapes st p >>= f) :=
  op_bindV (V := GPo P0 q) (op_updateFromNeighbourShapes st p) (fun s _ => gp_ufns st p q hs s) hf

theorem op_getBE (p) : Pres (RPo P0) (getBE p) := by
  unfold getBE; repeat' op_mv
theorem op_removeTicker (p) : Pres (RPo P0) (removeTicker p) := by
  intro s; unfold removeTicker; show RPo P0 s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact op_same rfl rfl
theorem op_removeBlockEntity (p) : Pres (RPo P0) (removeBlockEntity p) := by
  have := op_removeTicker (P0 := P0) p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | op_mv)
theorem op_updateTicker (id) : Pres (RPo P0) (updateTicker id) := by
  have := op_removeTicker (P0 := P0)
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | op_mv)
theorem op_setBlockEntity (id) : Pres (RPo P0) (setBlockEntity id) := by
  have := op_updateTicker (P0 := P0) id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | op_mv)
theorem op_playNote (st p) : Pres (RPo P0) (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact op_blockEvent _ | op_mv)

def EngOP (P0 : Pos) (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, GPo P0 a1 a2 → Pres (RPo P0) (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, GPo P0 a1 a2 → Pres (RPo P0) (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres (RPo P0) (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres (RPo P0) (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres (RPo P0) (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, GPo P0 a2 a1 → Pres (RPo P0) (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres (RPo P0) (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres (RPo P0) (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres (RPo P0) (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres (RPo P0) (addAndRun n a0)) ∧
    (Pres (RPo P0) (runUpdates n)) ∧
    (Pres (RPo P0) (innerRun n)) ∧
    (∀ a0, Pres (RPo P0) (runNext n a0)) ∧
    (∀ a0 a1, Pres (RPo P0) (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres (RPo P0) (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, (pistonT a0.btype = true → a1 = P0) → Pres (RPo P0) (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, a0 = P0 → Pres (RPo P0) (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres (RPo P0) (beFinalTick n a0)) ∧
    (∀ a0, Pres (RPo P0) (beTick n a0)) ∧
    (∀ a0 a1, Pres (RPo P0) (blockTick n a0 a1))

theorem op_outOfFuel {α} [Inhabited α] : Pres (RPo P0) (outOfFuel : M α) :=
  pres_bind op_trans (op_setOos _) (fun _ => pres_pure op_refl _)

theorem engOP_zero : EngOP P0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4 _; rw [setBlock.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2 a3 _; rw [chunkSet.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2 a3 a4 _; rw [updateOrDestroy.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact op_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact op_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact op_outOfFuel
  · rw [runUpdates.eq_1]; exact op_outOfFuel
  · rw [innerRun.eq_1]; exact op_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact op_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact op_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2 a3 _; rw [triggerEvent.eq_1]; exact op_outOfFuel
  · intro a0 a1 a2 a3 _; rw [moveBlocks.eq_1]; exact op_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact op_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact op_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact op_outOfFuel

set_option hygiene false in
macro "gp_tac" : tactic => `(tactic| first | assumption | exact Or.inr rfl | (with_unfolding_all exact Or.inr rfl) | (with_unfolding_all exact Or.inl rfl) | (with_unfolding_all (left; decide)))

set_option hygiene false in
macro "op_step" : tactic => `(tactic| first
  | (with_reducible refine op_bindGet (fun _ hv => ?_))
  | (with_reducible refine op_bindBeOf (fun _ hv => ?_))
  | (with_reducible refine op_bindUfns (by gp_tac) (fun _ hv => ?_))
  | (with_reducible refine op_bindShape (by gp_tac) (fun _ hv => ?_))
  | with_reducible exact op_playNote _ _
  | with_reducible exact op_updateFromNeighbourShapes _ _
  | with_reducible exact op_updateShape _ _ _ _ _
  | with_reducible exact h0 _ _ _ _ _ (by gp_tac)
  | with_reducible exact h1 _ _ _ _ (by gp_tac)
  | with_reducible exact h2 _ _ _ _
  | with_reducible exact h3 _ _ _
  | with_reducible exact h4 _ _ _ _
  | with_reducible exact h5 _ _ _ _ _ (by gp_tac)
  | with_reducible exact h6 _ _ _
  | with_reducible exact h7 _ _
  | with_reducible exact h8 _ _ _ _
  | with_reducible exact h9 _
  | with_reducible exact h10
  | with_reducible exact h11
  | with_reducible exact h12 _
  | with_reducible exact h13 _ _
  | with_reducible exact h14 _ _
  | with_reducible exact h16 _ _ _ _ (by first | rfl | assumption)
  | with_reducible exact h17 _
  | with_reducible exact h18 _
  | with_reducible exact h19 _ _
  | with_reducible exact op_scheduleTick _ _ _
  | with_reducible exact op_blockEvent _
  | with_reducible exact op_writeCell _ _ _ _ (by gp_tac)
  | with_reducible exact op_getBE _
  | with_reducible exact op_removeBlockEntity _
  | with_reducible exact op_setBlockEntity _
  | with_reducible exact op_updateTicker _
  | exact op_newBE _ _ _ _ _ _ (by gp_tac)
  | op_mv)

set_option maxHeartbeats 8000000 in
theorem engOP_succ_0 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2 a3 a4, GPo P0 a1 a2 → Pres (RPo P0) (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hsf
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_1 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2 a3, GPo P0 a1 a2 → Pres (RPo P0) (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 hsf
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_2 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2 a3, Pres (RPo P0) (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_3 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2, Pres (RPo P0) (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_4 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2 a3, Pres (RPo P0) (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_5 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2 a3 a4, GPo P0 a2 a1 → Pres (RPo P0) (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hsf
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_6 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2, Pres (RPo P0) (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_7 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1, Pres (RPo P0) (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_8 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1 a2 a3, Pres (RPo P0) (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_9 (n : Nat) (ih : EngOP P0 n) : (∀ a0, Pres (RPo P0) (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_10 (n : Nat) (ih : EngOP P0 n) : (Pres (RPo P0) (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_11 (n : Nat) (ih : EngOP P0 n) : (Pres (RPo P0) (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_12 (n : Nat) (ih : EngOP P0 n) : (∀ a0, Pres (RPo P0) (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_13 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1, Pres (RPo P0) (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_14 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1, Pres (RPo P0) (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_19 (n : Nat) (ih : EngOP P0 n) : (∀ a0 a1, Pres (RPo P0) (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' op_step

set_option maxHeartbeats 8000000 in
theorem engOP_succ_15 (n : Nat) (ih : EngOP P0 n) :
    (∀ a0 a1 a2 a3, (pistonT a0.btype = true → a1 = P0) → Pres (RPo P0) (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 hP
  cases a0 with
  | piston sk f e =>
    have hp : a1 = P0 := hP (by cases sk <;> rfl)
    subst hp
    rw [triggerEvent.eq_def]
    dsimp (config := {zeta := false}) only
    repeat' op_step
  | _ =>
    rw [triggerEvent.eq_def]
    dsimp (config := {zeta := false}) only
    repeat' op_step

theorem shape_np' {l : List Pos} {g : Pos → BS} (hres : ∀ q ∈ l, pistonT (g q).btype = false) {x : Pos × BS}
    (hx : x ∈ l.zip (l.map g)) : pistonT x.2.btype = false := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | h
    · exact hres a (by simp)
    · exact ih (fun q hq => hres q (by simp [hq])) h

theorem shape_np {l : List Pos} {g : Pos → BS} (hres : ∀ q ∈ l, pistonT (g q).btype = false) {x : Pos × BS}
    (hx : x ∈ (l.zip (l.map g)).reverse) : pistonT x.2.btype = false :=
  shape_np' hres (List.mem_reverse.1 hx)

set_option hygiene false in
macro "op_step3" : tactic => `(tactic| first
  | with_reducible refine pres_forIn_mem op_refl op_trans _ _ (fun _ _ _ => ?_)
  | exact op_newBE _ _ _ _ _ _ (Or.inl (shape_np hres ‹_›))
  | op_step)

set_option maxHeartbeats 8000000 in
theorem mbRest_op (n : Nat) (ih : EngOP P0 n) (p : Pos) (dir : Dir) (sticky ext : Bool) (hp : p = P0) :
    Pres (RPo P0) (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s hQ
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres (RPo P0) _) => g s hQ) (by repeat' op_step)
  · simp only [h]
    exact (fun (g : Pres (RPo P0) _) => g s hQ) (by repeat' op_step)
  · simp only [h]
    rw [get_run_eq]
    have hres : ∀ q ∈ r.toPush, pistonT (s.get q).btype = false := fun q hq => by
      rcases hQ.1 q with h' | h'
      · exact h'
      · exact absurd (h'.trans hp.symm) ((resolve_facts s p dir ext r h).2.2.2.1 q hq).2
    refine (fun (g : Pres (RPo P0) _) => g s hQ) ?_
    repeat' op_step3

set_option maxHeartbeats 8000000 in
theorem engOP_succ_16 (n : Nat) (ih : EngOP P0 n) :
    (∀ a0 a1 a2 a3, a0 = P0 → Pres (RPo P0) (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 hp t
  rw [mb_run]
  refine op_trans _ _ _ ?_ (mbRest_op n ih0 a0 a1 a2 a3 hp _)
  cases a3
  · show RPo P0 t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact op_refl t | exact h0 _ _ _ _ _ (Or.inl rfl) t
  · exact op_refl t

theorem op_match_mv {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres (RPo P0) (A s f)) (hB : Pres (RPo P0) B) :
    Pres (RPo P0) (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engOP_succ_17 (n : Nat) (ih : EngOP P0 n) : (∀ a0, Pres (RPo P0) (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine op_bindBeOf (fun be hbe => ?_)
  refine pres_ite ?_ (pres_pure op_refl _)
  refine pres_bind op_trans (op_beSet _ _ (fun _ => ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind op_trans (op_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind op_trans (op_beSet _ _ (fun _ => ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind op_trans (op_getS _) (fun x => ?_)
  refine op_match_mv x _ _ (fun _ _ => ?_) (pres_pure op_refl _)
  show Pres (RPo P0) (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · refine op_bindV (V := GPo P0 be.pos) (pres_pure op_refl _) (fun s hq => Or.inl rfl) (fun ns hns => ?_)
    exact pres_bind op_trans (pres_discard (h0 _ _ _ _ _ hns)) (fun _ => h9 _)
  · refine op_bindUfns hbe (fun ns hns => ?_)
    exact pres_bind op_trans (pres_discard (h0 _ _ _ _ _ hns)) (fun _ => h9 _)

theorem engOP_succ_18 (n : Nat) (ih : EngOP P0 n) : (∀ a0, Pres (RPo P0) (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  refine pres_bind op_trans (pres_get op_refl) (fun s0 => ?_)
  refine pres_bind op_trans (op_beSet _ _ (fun _ => ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine op_bindBeOf (fun be hbe => ?_)
  refine pres_ite ?_ (op_beSet _ _ (fun _ => ⟨rfl, rfl⟩))
  refine pres_bind op_trans (op_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind op_trans (op_beSet _ _ (fun _ => ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind op_trans (op_getS _) (fun x => ?_)
  refine op_match_mv x _ _ (fun _ _ => ?_) (pres_pure op_refl _)
  refine op_bindUfns hbe (fun ns hns => ?_)
  refine pres_ite ?_ ?_
  · exact pres_bind op_trans (pres_discard (h0 _ _ _ _ _ hbe)) (fun _ => h5 _ _ _ _ _ hns)
  · exact pres_bind op_trans (pres_discard (h0 _ _ _ _ _ hns)) (fun _ => h9 _)

theorem engOP_succ (n : Nat) (ih : EngOP P0 n) : EngOP P0 (n+1) :=
  ⟨engOP_succ_0 n ih, engOP_succ_1 n ih, engOP_succ_2 n ih, engOP_succ_3 n ih, engOP_succ_4 n ih, engOP_succ_5 n ih,
   engOP_succ_6 n ih, engOP_succ_7 n ih, engOP_succ_8 n ih, engOP_succ_9 n ih, engOP_succ_10 n ih, engOP_succ_11 n ih,
   engOP_succ_12 n ih, engOP_succ_13 n ih, engOP_succ_14 n ih, engOP_succ_15 n ih, engOP_succ_16 n ih,
   engOP_succ_17 n ih, engOP_succ_18 n ih, engOP_succ_19 n ih⟩

theorem engOP (n : Nat) : EngOP P0 n := by
  induction n with
  | zero => exact engOP_zero
  | succ n ih => exact engOP_succ n ih

theorem op_boundTick (n id : Nat) : Pres (RPo P0) (boundTick n id) := by
  have hb : ∀ a0, Pres (RPo P0) (beTick n a0) := fun a0 => (engOP n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | op_mv)

theorem op_tbody (n w kept) : Pres (RPo P0) (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact op_boundTick n _ | op_mv)

theorem ph1_op (n : Nat) : Pres (RPo P0) (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres (RPo P0) (blockTick n a0 a1) := fun a0 a1 =>
    (engOP n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | op_mv)

theorem ph2_op (n : Nat) : Pres (RPo P0) (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact op_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, (pistonT a0.btype = true → a1 = P0) → Pres (RPo P0) (triggerEvent k a0 a1 a2 a3) :=
      fun a0 a1 a2 a3 => (engOP k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first
      | (with_reducible refine op_bindGet (fun _ hv => ?_))
      | with_reducible exact hT _ _ _ _ (fun hp => gp_imp hv hp)
      | with_reducible exact ih
      | op_mv)

theorem ph3_op (n : Nat) : Pres (RPo P0) (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list op_refl op_trans l ([] : List Nat) (f := tbody n) (fun w k => op_tbody (P0 := P0) n w k)
  repeat' (first | with_reducible exact this _ | op_mv)

end UM.Speed
#print axioms UM.Speed.ph2_op
#print axioms UM.Speed.ph3_op
