import UM.Speed.InvPres
import UM.Speed.Resolve
import UM.Speed.P2Erase

/-! ## (from InvPresMv) -/
/-
  UM.Speed.InvPresMv : `Inv'' = Inv' + movedOK`, conditional on the movedOK-preservation of the three phases
  (`MvPhases`), which is the only part not proved yet (moveBlocks' `moved` fields).
-/

namespace UM.Speed
open UM

structure Inv'' (s : St) : Prop where
  base : Inv' s
  moved : mvOK s

theorem Inv''.toInv {s : St} (h : Inv'' s) : Inv s :=
  ⟨h.base.idle, h.base.ticking, h.base.pend, h.base.J.mapSize, h.base.mapLive, h.base.J.live,
    h.base.tickOnce, h.moved⟩

theorem inv''_of_ofList {s : St} (hb : s.bes = #[]) (hm : ∀ p, s.beMap p = none) (hw : s.wr = #[])
    (ht : ∀ p, s.tickerAt p = none) (htk : s.tickers = []) (hp : s.pendingT = [])
    (hu : s.upStack = [] ∧ s.upAdded = [] ∧ s.upCount = 0) (hk : s.tickingBE = false) : Inv'' s :=
  ⟨inv'_of_empty hb hm hw ht htk hp hu hk, fun id h => by rw [hb] at h; simp at h⟩

/-- the missing piece: `movedOK` survives the phases / one event (needs the moveBlocks shadow). -/
def MvPhases : Prop :=
  (∀ n s, mvOK s → mvOK (ph1 n s)) ∧ (∀ n s, mvOK s → (ph2 n s).oos = none → mvOK (ph2 n s)) ∧
  (∀ n s, mvOK s → mvOK (ph3 n s))

def MvEvent : Prop := ∀ k st p b0 b1 (s : St), mvOK s → ((triggerEvent k st p b0 b1).run s).2.oos = none →
  mvOK ((triggerEvent k st p b0 b1).run s).2

def InvSpecJM : Prop :=
  (∀ n s, Inv'' s → s.handling = true → (ph1 n s).oos = none → Inv'' (ph1 n s)) ∧
  (∀ n s, Inv'' s → s.handling = true → (ph2 n s).oos = none → Inv'' (ph2 n s)) ∧
  (∀ n s, Inv'' s → s.handling = false → (ph3 n s).oos = none → Inv'' (ph3 n s))

theorem invSpecJM_of (h : MvPhases) : InvSpecJM :=
  ⟨fun n s a _ ho => ⟨inv'_ph1 n s a.base ho, h.1 n s a.moved⟩,
   fun n s a _ ho => ⟨inv'_ph2 n s a.base ho, h.2.1 n s a.moved ho⟩,
   fun n s a _ ho => ⟨inv'_ph3 n s a.base ho, h.2.2 n s a.moved⟩⟩

theorem trigger_inv''_of (h : MvEvent) (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) (a : Inv'' s)
    (ho : ((triggerEvent k st p b0 b1).run s).2.oos = none) : Inv'' ((triggerEvent k st p b0 b1).run s).2 :=
  ⟨trigger_inv' k st p b0 b1 s a.base ho, h k st p b0 b1 s a.moved ho⟩

end UM.Speed

/-! ## (from InvPresMv2) -/
/-
  UM.Speed.InvPresMv : `movedOK` (no block entity carries a moving_piston) and the final `Inv''`.
-/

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

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X

theorem get_run_eq {α} (f : St → M α) (s : St) : (get >>= f).run s = (f s).run s := rfl

set_option hygiene false in
macro "rm_step3" : tactic => `(tactic| first
  | with_reducible refine pres_forIn_mem rm_refl rm_trans _ _ (fun _ _ _ => ?_)
  | exact rm_newBE _ _ _ _ _ _ (shape_nm hres ‹_›)
  | rm_step)

set_option maxHeartbeats 8000000 in
theorem mbRest_mv (n : Nat) (ih : EngM n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RM (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RM _) => g s) (by repeat' rm_step) 
  · simp only [h]
    exact (fun (g : Pres RM _) => g s) (by repeat' rm_step) 
  · simp only [h]
    rw [get_run_eq]
    have hres := resolve_nm s p dir ext r h
    refine (fun (g : Pres RM _) => g s) ?_
    repeat' rm_step3

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_0 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3 a4, Pres RM (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_1 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_2 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_3 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2, Pres RM (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_4 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_5 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3 a4, Pres RM (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_6 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2, Pres RM (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_7 (n : Nat) (ih : EngM n) : (∀ a0 a1, Pres RM (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_8 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_9 (n : Nat) (ih : EngM n) : (∀ a0, Pres RM (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_10 (n : Nat) (ih : EngM n) : (Pres RM (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_11 (n : Nat) (ih : EngM n) : (Pres RM (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_12 (n : Nat) (ih : EngM n) : (∀ a0, Pres RM (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_13 (n : Nat) (ih : EngM n) : (∀ a0 a1, Pres RM (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_14 (n : Nat) (ih : EngM n) : (∀ a0 a1, Pres RM (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_15 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_16 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rm_trans _ _ _ ?_ (mbRest_mv n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RM t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rm_refl t | exact h0 _ _ _ _ _ t
  · exact rm_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_19 (n : Nat) (ih : EngM n) : (∀ a0 a1, Pres RM (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rm_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RM (A s f)) (hB : Pres RM B) :
    Pres RM (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engM_succ_17 (n : Nat) (ih : EngM n) : (∀ a0, Pres RM (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rm_trans (rm_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rm_refl _)
  refine pres_bind rm_trans (rm_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rm_trans (rm_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rm_trans (rm_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rm_trans (rm_getS _) (fun x => ?_)
  refine rm_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rm_refl _)
  show Pres RM (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · exact pres_bind rm_trans (pres_pure rm_refl _) (fun _ => pres_bind rm_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact pres_bind rm_trans (rm_updateFromNeighbourShapes _ _) (fun _ => pres_bind rm_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rm_match_mv {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RM (A s f)) (hB : Pres RM B) :
    Pres RM (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engM_succ_18 (n : Nat) (ih : EngM n) : (∀ a0, Pres RM (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  refine pres_bind rm_trans (pres_get rm_refl) (fun s0 => ?_)
  refine pres_bind rm_trans (rm_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rm_trans (rm_beOf _) (fun be => ?_)
  refine pres_ite ?_ (rm_beSet _ _ (fun _ => rfl))
  refine pres_bind rm_trans (rm_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rm_trans (rm_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rm_trans (rm_getS _) (fun x => ?_)
  refine rm_match_mv x _ _ (fun _ _ => ?_) (pres_pure rm_refl _)
  refine pres_bind rm_trans (rm_updateFromNeighbourShapes _ _) (fun ns => ?_)
  refine pres_ite ?_ ?_
  · exact pres_bind rm_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h5 _ _ _ _ _)
  · exact pres_bind rm_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _)

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engM_succ (n : Nat) (ih : EngM n) : EngM (n+1) :=
  ⟨engM_succ_0 n ih, engM_succ_1 n ih, engM_succ_2 n ih, engM_succ_3 n ih, engM_succ_4 n ih, engM_succ_5 n ih, engM_succ_6 n ih, engM_succ_7 n ih, engM_succ_8 n ih, engM_succ_9 n ih, engM_succ_10 n ih, engM_succ_11 n ih, engM_succ_12 n ih, engM_succ_13 n ih, engM_succ_14 n ih, engM_succ_15 n ih, engM_succ_16 n ih, engM_succ_17 n ih, engM_succ_18 n ih, engM_succ_19 n ih⟩

theorem engM (n : Nat) : EngM n := by
  induction n with
  | zero => exact engM_zero
  | succ n ih => exact engM_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem rm_boundTick (n id : Nat) : Pres RM (boundTick n id) := by
  have hb : ∀ a0, Pres RM (beTick n a0) := fun a0 => (engM n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | mv_step)

theorem rm_tbody (n w kept) : Pres RM (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rm_boundTick n _ | mv_step)

theorem ph1_rm (n : Nat) : Pres RM (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RM (blockTick n a0 a1) := fun a0 a1 =>
    (engM n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | mv_step)

theorem ph2_rm (n : Nat) : Pres RM (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rm_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RM (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engM k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | mv_step)

theorem ph3_rm (n : Nat) : Pres RM (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rm_refl rm_trans l ([] : List Nat) (f := tbody n) (fun w k => rm_tbody n w k)
  repeat' (first | with_reducible exact this _ | mv_step)


theorem mvPhases : MvPhases :=
  ⟨fun n s h => ph1_rm n s h, fun n s h _ => ph2_rm n s h, fun n s h => ph3_rm n s h⟩

theorem mvEvent : MvEvent := fun k st p b0 b1 s h _ =>
  (engM k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s h

end UM.Speed
