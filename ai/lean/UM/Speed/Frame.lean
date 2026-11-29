/-
  UM.Speed.Frame (framework copied from the old Bridge.Pres) : a reusable framework for two-state properties `R s s'` of the fuelled engine.
  `Pres R m` : running `m` from any state yields a state related to it by `R`.
-/
import Lean
import UM.Speed.Reduce

namespace UM.Speed
open UM

def Pres (R : St → St → Prop) {α} (m : M α) : Prop := ∀ s, R s (m.run s).2

set_option linter.unusedSectionVars false
section Lemmas
variable {R : St → St → Prop}

theorem pres_pure (hrefl : ∀ s, R s s) {α} (a : α) : Pres R (pure a : M α) := fun s => hrefl s
theorem pres_get (hrefl : ∀ s, R s s) : Pres R (get : M St) := fun s => hrefl s

theorem pres_bind (htrans : ∀ a b c, R a b → R b c → R a c) {α β} {x : M α} {f : α → M β}
    (hx : Pres R x) (hf : ∀ a, Pres R (f a)) : Pres R (x >>= f) :=
  fun s => htrans _ _ _ (hx s) (hf (x.run s).1 (x.run s).2)

theorem pres_map {α β} (g : α → β) {x : M α} (hx : Pres R x) : Pres R (g <$> x) :=
  fun s => hx s

theorem pres_discard {α} {x : M α} (hx : Pres R x) : Pres R (discard x) := fun s => hx s

theorem pres_modify {f : St → St} (h : ∀ s, R s (f s)) : Pres R (modify f) := fun s => h s

theorem pres_ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : Pres R a) (hb : Pres R b) :
    Pres R (if c then a else b) := by
  by_cases h : c <;> simp [h] <;> assumption

theorem pres_forIn_list (hr : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    {α β} (l : List α) (b : β) {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, Pres R (f a b)) : Pres R (forIn l b f) := by
  induction l generalizing b with
  | nil => exact pres_pure hr _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine pres_bind htrans (hf a b) ?_
    intro r
    cases r with
    | done b => exact pres_pure hr _
    | yield b => exact ih b

theorem pres_forM_list (hr : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    {α} (l : List α) {f : α → M PUnit} (hf : ∀ a, Pres R (f a)) : Pres R (l.forM f) := by
  induction l with
  | nil => exact pres_pure hr _
  | cons a l ih => exact pres_bind htrans (hf a) (fun _ => ih)

theorem pres_foldlM_list (hr : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    {α β} (l : List α) (b : β) {f : β → α → M β} (hf : ∀ b a, Pres R (f b a)) :
    Pres R (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact pres_pure hr _
  | cons a l ih => exact pres_bind htrans (hf b a) (fun _ => ih _)

/-- join points (`have __do_jp := ...`): keep them abstract instead of duplicating their bodies. -/
def PresK (R : St → St → Prop) {α β} (jp : α → M β) : Prop := ∀ r, Pres R (jp r)
theorem PresK.app {jp : α → M β} (h : PresK R jp) (r) : Pres R (jp r) := h r

theorem pres_have {α β γ} {v : α → M β} {b : (α → M β) → M γ}
    (hv : ∀ r, Pres R (v r)) (hb : ∀ jp : α → M β, PresK R jp → Pres R (b jp)) :
    Pres R (have jp := v; b jp) := hb v hv

end Lemmas

variable {R : St → St → Prop}

structure PrimOK (R : St → St → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ a b c, R a b → R b c → R a c
  setOos : ∀ r, Pres R (setOos r)
  writeCell : ∀ site p old new, Pres R (writeCell site p old new)
  scheduleTick : ∀ p t d, Pres R (scheduleTick p t d)
  blockEvent : ∀ e, Pres R (blockEvent e)
  beSet : ∀ id f, Pres R (beSet id f)
  newBE : ∀ p c m d e s, Pres R (newBE p c m d e s)
  setBlockEntity : ∀ id, Pres R (setBlockEntity id)
  removeBlockEntity : ∀ p, Pres R (removeBlockEntity p)
  updateTicker : ∀ id, Pres R (updateTicker id)
  removeTicker : ∀ p, Pres R (removeTicker p)
  getBE : ∀ p, Pres R (getBE p)
  /-- the `modify`s of addAndRun / runUpdates / innerRun (only the neighbour-updater stack fields change) -/
  upd : ∀ s a b c, R s { s with upStack := a, upAdded := b, upCount := c }

/-- extra facts for the `modify`s of Tick.lean. -/
structure TickOK (R : St → St → Prop) extends PrimOK R : Prop where
  ticks : ∀ s l, R s { s with ticks := l }
  evs : ∀ s l, R s { s with events := l }
  bet : ∀ s a b c, R s { s with tickingBE := a, tickers := b, pendingT := c }

/-- additionally the `handling`/`gameTime` write of `serverTick`. -/
structure ServerOK (R : St → St → Prop) extends TickOK R : Prop where
  clock : ∀ s h g, R s { s with handling := h, gameTime := g }

/-- all 20 mutual engine functions preserve `R` at fuel `n`. -/
def EngP (R : St → St → Prop) (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres R (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres R (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres R (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres R (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres R (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres R (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres R (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres R (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres R (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres R (addAndRun n a0)) ∧
    (Pres R (runUpdates n )) ∧
    (Pres R (innerRun n )) ∧
    (∀ a0, Pres R (runNext n a0)) ∧
    (∀ a0 a1, Pres R (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres R (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres R (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres R (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres R (beFinalTick n a0)) ∧
    (∀ a0, Pres R (beTick n a0)) ∧
    (∀ a0 a1, Pres R (blockTick n a0 a1))

theorem pres_outOfFuel (P : PrimOK R) {α} [Inhabited α] : Pres R (outOfFuel : M α) :=
  pres_bind P.trans (P.setOos _) (fun _ => pres_pure P.refl _)

theorem engP_zero (P : PrimOK R) : EngP R 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0; rw [addAndRun.eq_1]; exact pres_outOfFuel P (α := _)
  · rw [runUpdates.eq_1]; exact pres_outOfFuel P (α := _)
  · rw [innerRun.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0; rw [runNext.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0; rw [beFinalTick.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0; rw [beTick.eq_1]; exact pres_outOfFuel P (α := _)
  · intro a0 a1; rw [blockTick.eq_1]; exact pres_outOfFuel P (α := _)

open Lean Elab Tactic in
/-- succeeds iff the monadic term of a `Pres R m` goal is syntactically a `have` (join point). -/
elab "pres_is_have" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  unless t.getAppArgs.back?.any (·.isAppOf ``letFun) do throwError "not a have"

theorem pres_getS (P : PrimOK R) (p) : Pres R (getS p) := fun s => P.refl s
theorem pres_beOf (P : PrimOK R) (id) : Pres R (beOf id) := fun s => P.refl s

macro "pres_basic" P:ident : tactic => `(tactic| first
  | with_reducible exact pres_getS $P _
  | with_reducible exact pres_beOf $P _
  | with_reducible exact ($P).setOos _
  | with_reducible exact ($P).writeCell _ _ _ _
  | with_reducible exact ($P).scheduleTick _ _ _
  | with_reducible exact ($P).blockEvent _
  | with_reducible exact ($P).beSet _ _
  | with_reducible exact ($P).newBE _ _ _ _ _ _
  | with_reducible exact ($P).setBlockEntity _
  | with_reducible exact ($P).removeBlockEntity _
  | with_reducible exact ($P).updateTicker _
  | with_reducible exact ($P).removeTicker _
  | with_reducible exact ($P).getBE _
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure ($P).refl _
  | with_reducible exact pres_get ($P).refl
  | with_reducible refine pres_bind ($P).trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list ($P).refl ($P).trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list ($P).refl ($P).trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list ($P).refl ($P).trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); exact ($P).upd _ _ _ _)
  | dsimp only
  | split)


theorem pres_setOos_ (P : PrimOK R) {α} [Inhabited α] : Pres R (outOfFuel : M α) := pres_outOfFuel P

theorem pres_playNote (P : PrimOK R) (st p) : Pres R (playNote st p) := by
  unfold playNote
  repeat' pres_basic P

theorem pres_updateShape (P : PrimOK R) (st p d np ns) : Pres R (updateShape st p d np ns) := by
  unfold updateShape
  repeat' pres_basic P

theorem pres_updateFromNeighbourShapes (P : PrimOK R) (st p) : Pres R (updateFromNeighbourShapes st p) :=
  pres_foldlM_list P.refl P.trans _ _ (fun _ _ =>
    pres_bind P.trans (pres_bind P.trans (pres_get P.refl) (fun _ => pres_pure P.refl _))
      (fun _ => pres_updateShape P _ _ _ _ _))

set_option hygiene false in
macro "pres_step" P:ident : tactic => `(tactic| first
  | with_reducible exact pres_playNote P _ _
  | with_reducible exact pres_updateFromNeighbourShapes P _ _
  | with_reducible exact pres_updateShape P _ _ _ _ _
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
  | pres_basic $P
  )

set_option maxHeartbeats 2000000 in
theorem engP_succ (P : PrimOK R) (n : Nat) (ih : EngP R n) : EngP R (n+1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2 a3; rw [chunkSet.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2 a3; rw [onPlace.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2; rw [affectRemoval.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2; rw [destroyBlock.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1; rw [updateNeighborsAt.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0; rw [addAndRun.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · rw [runUpdates.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · rw [innerRun.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0; rw [runNext.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1; rw [updateNeighborsInFront.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1; rw [checkIfExtend.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0; rw [beFinalTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0; rw [beTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P
  · intro a0 a1; rw [blockTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' pres_step P

theorem engP (P : PrimOK R) (n : Nat) : EngP R n := by
  induction n with
  | zero => exact engP_zero P
  | succ n ih => exact engP_succ P n ih

/-! ## Tick.lean -/

set_option hygiene false in
macro "pres_tstep" : tactic => `(tactic| first
  | (refine pres_modify (fun s => ?_); first | exact T.clock _ _ _ | exact T.ticks _ _ | exact T.evs _ _ | exact T.bet _ _ _ _)
  | with_reducible exact hrb
  | with_reducible exact hb _
  | with_reducible assumption
  | pres_step P)

theorem pres_blockTicksPhase (T : TickOK R) (n : Nat) : Pres R (blockTicksPhase n) := by
  have P := T.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P n
  have hrb : True := trivial
  unfold blockTicksPhase
  repeat' pres_tstep

theorem pres_runBlockEvents (T : TickOK R) (n : Nat) : Pres R (runBlockEvents n) := by
  have P := T.toPrimOK
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact pres_setOos_ P
  | succ k hrb =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P k
    rw [runBlockEvents.eq_2]
    repeat' pres_tstep

theorem pres_boundTick (T : TickOK R) (n id : Nat) : Pres R (boundTick n id) := by
  have P := T.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P n
  have hrb : True := trivial
  unfold boundTick
  repeat' pres_tstep

theorem pres_tickBlockEntities (T : TickOK R) (n : Nat) : Pres R (tickBlockEntities n) := by
  have P := T.toPrimOK
  have hb := pres_boundTick T n
  have hrb : True := trivial
  unfold tickBlockEntities
  repeat' pres_tstep

/-! ## Instance: Frame -/

/-- unchanged world, log, oos. -/
def Q (s s' : St) : Prop := s'.world = s.world ∧ s'.log = s.log ∧ s'.oos = s.oos ∧ s'.handling = s.handling

theorem q_refl (s : St) : Q s s := ⟨rfl, rfl, rfl, rfl⟩
theorem q_trans (a b c : St) : Q a b → Q b c → Q a c := by
  rintro ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩; exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4⟩

theorem frame_of_q {a b : St} (h : Q a b) : Frame a b :=
  ⟨⟨[], h.2.1⟩, fun p hp => absurd (by rw [h.1]) hp, fun x => by rw [h.2.2.1]; exact x⟩

theorem q_beSet (id f) : Pres Q (beSet id f) := fun _ => q_refl _
theorem q_removeTicker (p) : Pres Q (removeTicker p) := by
  intro s; unfold removeTicker; show Q s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

macro "qp_step" : tactic => `(tactic| first
  | with_reducible exact pres_getS ⟨q_refl, q_trans⟩ _
  | with_reducible exact q_beSet _ _
  | with_reducible exact q_removeTicker _
  | with_reducible exact pres_beOf ⟨q_refl, q_trans⟩ _
  | with_reducible exact pres_pure q_refl _
  | with_reducible exact pres_get q_refl
  | (refine pres_modify (fun s => ?_); first | exact ⟨rfl, rfl, rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl, rfl, rfl⟩))
  | with_reducible refine pres_bind q_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible assumption
  | dsimp only
  | split)

theorem q_getBE (p) : Pres Q (getBE p) := by
  unfold getBE; repeat' qp_step

theorem q_removeBlockEntity (p) : Pres Q (removeBlockEntity p) := by
  unfold removeBlockEntity; repeat' qp_step

theorem q_updateTicker (id) : Pres Q (updateTicker id) := by
  unfold updateTicker; repeat' qp_step

theorem q_setBlockEntity (id) : Pres Q (setBlockEntity id) := by
  have := q_updateTicker id
  unfold setBlockEntity; repeat' qp_step

theorem frame_setOos (r) : Pres Frame (setOos r) := by
  intro s; unfold setOos; show Frame s (if s.oos.isNone then _ else s)
  split
  · exact ⟨⟨[], rfl⟩, fun p hp => absurd rfl hp, fun h => by simp⟩
  · exact frame_refl s

theorem frame_writeCell (site p old new) : Pres Frame (writeCell site p old new) := by
  intro s
  refine ⟨⟨[_], rfl⟩, ?_, id⟩
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact ⟨[_], rfl, old, new, site, by simp⟩
  · exfalso; apply hq
    show updFun s.world p new q = s.world q
    simp [updFun, hqp]

/-- Frame satisfies every engine primitive hypothesis. -/
theorem frameTickOK : TickOK Frame where
  refl := frame_refl
  trans := fun _ _ _ => frame_trans
  setOos := frame_setOos
  writeCell := frame_writeCell
  scheduleTick := fun _ _ _ _ => ⟨⟨[_], rfl⟩, fun p hp => absurd rfl hp, id⟩
  blockEvent := fun _ _ => ⟨⟨[_], rfl⟩, fun p hp => absurd rfl hp, id⟩
  beSet := fun _ _ _ => frame_refl _
  newBE := fun _ _ _ _ _ _ _ => ⟨⟨[_], rfl⟩, fun p hp => absurd rfl hp, id⟩
  setBlockEntity := fun id s => frame_of_q (q_setBlockEntity id s)
  removeBlockEntity := fun p s => frame_of_q (q_removeBlockEntity p s)
  updateTicker := fun id s => frame_of_q (q_updateTicker id s)
  removeTicker := fun p s => frame_of_q (q_removeTicker p s)
  getBE := fun p s => frame_of_q (q_getBE p s)
  upd := fun _ _ _ _ => frame_refl _
  ticks := fun _ _ => frame_refl _
  evs := fun _ _ => frame_refl _
  bet := fun _ _ _ _ => frame_refl _

/-! ## The Spec -/

theorem frameSpec : FrameSpec :=
  ⟨fun n s => pres_blockTicksPhase frameTickOK n s,
   fun n s => pres_runBlockEvents frameTickOK n s,
   fun n s => pres_tickBlockEntities frameTickOK n s⟩

/-! ## Handling flag -/

def HR (s s' : St) : Prop := s'.handling = s.handling

theorem hr_setOos (r) : Pres HR (setOos r) := by
  intro s; unfold setOos; show HR s (if s.oos.isNone then _ else s)
  split <;> exact rfl

theorem hr_of_q {a b : St} (h : Q a b) : HR a b := h.2.2.2

theorem hrTickOK : TickOK HR where
  refl := fun _ => rfl
  trans := fun _ _ _ h k => k.trans h
  setOos := hr_setOos
  writeCell := fun _ _ _ _ _ => rfl
  scheduleTick := fun _ _ _ _ => rfl
  blockEvent := fun _ _ => rfl
  beSet := fun _ _ _ => rfl
  newBE := fun _ _ _ _ _ _ _ => rfl
  setBlockEntity := fun id s => hr_of_q (q_setBlockEntity id s)
  removeBlockEntity := fun p s => hr_of_q (q_removeBlockEntity p s)
  updateTicker := fun id s => hr_of_q (q_updateTicker id s)
  removeTicker := fun p s => hr_of_q (q_removeTicker p s)
  getBE := fun p s => hr_of_q (q_getBE p s)
  upd := fun _ _ _ _ => rfl
  ticks := fun _ _ => rfl
  evs := fun _ _ => rfl
  bet := fun _ _ _ _ => rfl

theorem handSpec : HandSpec :=
  ⟨fun n s => pres_blockTicksPhase hrTickOK n s, fun n s => pres_tickBlockEntities hrTickOK n s⟩

end UM.Speed
#print axioms UM.Speed.frameSpec
#print axioms UM.Speed.handSpec
