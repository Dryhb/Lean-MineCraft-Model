/-
  UM.Speed.InvPresMv : `movedOK` (no block entity carries a moving_piston) and the final `Inv''`.
-/
import UM.Speed.InvPresMv
import UM.Speed.Resolve
import UM.Speed.P2EraseE

namespace UM.Speed
open UM

theorem pres_forIn_mem {R : St → St → Prop} (hr : ∀ s, R s s) (ht : ∀ a b c, R a b → R b c → R a c)
    {α β} (l : List α) (b : β) {f : α → β → M (ForInStep β)}
    (hf : ∀ a ∈ l, ∀ b, Pres R (f a b)) : Pres R (forIn l b f) := by
  induction l generalizing b with
  | nil => exact pres_pure hr _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine pres_bind ht (hf a (by simp) b) ?_
    intro r
    cases r with
    | done b => exact pres_pure hr _
    | yield b => exact ih b (fun x hx b' => hf x (by simp [hx]) b')

theorem pushed_nm (b : BS) (h : Pushed b = true) : b.isMoving = false := by
  cases b <;> simp_all [Pushed, BS.isMoving]

theorem resolve_nm (s : St) (p : Pos) (d : Dir) (e : Bool) (r : RSt) (h : resolve s p d e = some (true, r)) :
    ∀ q ∈ r.toPush, (s.get q).isMoving = false :=
  fun q hq => pushed_nm _ ((resolve_facts s p d e r h).2.2.2.1 q hq).1

theorem shape_nm' {l : List Pos} {g : Pos → BS} (hres : ∀ q ∈ l, (g q).isMoving = false) {x : Pos × BS}
    (hx : x ∈ l.zip (l.map g)) : x.2.isMoving = false := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | h
    · exact hres a (by simp)
    · exact ih (fun q hq => hres q (by simp [hq])) h

theorem shape_nm {l : List Pos} {g : Pos → BS} (hres : ∀ q ∈ l, (g q).isMoving = false) {x : Pos × BS}
    (hx : x ∈ (l.zip (l.map g)).reverse) : x.2.isMoving = false :=
  shape_nm' hres (List.mem_reverse.1 hx)


def EngM (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RM (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RM (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RM (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RM (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RM (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RM (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RM (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RM (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RM (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RM (addAndRun n a0)) ∧
    (Pres RM (runUpdates n)) ∧
    (Pres RM (innerRun n)) ∧
    (∀ a0, Pres RM (runNext n a0)) ∧
    (∀ a0 a1, Pres RM (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RM (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RM (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RM (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RM (beFinalTick n a0)) ∧
    (∀ a0, Pres RM (beTick n a0)) ∧
    (∀ a0 a1, Pres RM (blockTick n a0 a1))

theorem rm_outOfFuel {α} [Inhabited α] : Pres RM (outOfFuel : M α) :=
  pres_bind rm_trans (rm_setOos _) (fun _ => pres_pure rm_refl _)

theorem engM_zero : EngM 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rm_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rm_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rm_outOfFuel
  · rw [runUpdates.eq_1]; exact rm_outOfFuel
  · rw [innerRun.eq_1]; exact rm_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rm_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rm_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rm_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rm_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rm_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rm_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rm_outOfFuel

theorem rm_playNote (st p) : Pres RM (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rm_blockEvent _ | mv_step)
theorem rm_updateShape (st p d np ns) : Pres RM (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rm_scheduleTick _ _ _ | mv_step)
theorem rm_updateFromNeighbourShapes (st p) : Pres RM (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rm_refl rm_trans _ _ (fun _ _ =>
    pres_bind rm_trans (pres_bind rm_trans (pres_get rm_refl) (fun _ => pres_pure rm_refl _))
      (fun _ => rm_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rm_step" : tactic => `(tactic| first
  | with_reducible exact rm_playNote _ _
  | with_reducible exact rm_updateFromNeighbourShapes _ _
  | with_reducible exact rm_updateShape _ _ _ _ _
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
  | with_reducible exact rm_scheduleTick _ _ _
  | with_reducible exact rm_blockEvent _
  | with_reducible exact rm_writeCell _ _ _ _
  | with_reducible exact rm_getBE _
  | with_reducible exact rm_removeBlockEntity _
  | with_reducible exact rm_setBlockEntity _
  | with_reducible exact rm_updateTicker _
  | exact rm_newBE _ _ _ _ _ _ (by first | rfl | simp [BS.isMoving])
  | mv_step)


end UM.Speed
