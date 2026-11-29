/-
  UM.Bridge.Pres : a reusable framework for two-state properties `R s s'` of the fuelled engine.
  `Pres R m` : running `m` from any state yields a state related to it by `R`.
-/
import Lean
import UM.Tick
import UM.Flying

namespace UM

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
  clock : ∀ s h g, R s { s with handling := h, gameTime := g }
  ticks : ∀ s l, R s { s with ticks := l }
  evs : ∀ s l, R s { s with events := l }
  bet : ∀ s a b c, R s { s with tickingBE := a, tickers := b, pendingT := c }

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

/-- every `R`-primitive-respecting step makes `serverTick n` preserve `R`. -/
theorem pres_serverTick (T : TickOK R) (n : Nat) : Pres R (serverTick n) := by
  have P := T.toPrimOK
  have hrb : True := trivial
  have := pres_blockTicksPhase T n
  have := pres_runBlockEvents T n
  have := pres_tickBlockEntities T n
  unfold serverTick
  repeat' pres_tstep

/-! ## Instance: the ghost log only grows (suffix order) -/

def LogR (s s' : St) : Prop := ∃ l, s'.log = l ++ s.log

theorem logR_refl (s : St) : LogR s s := ⟨[], rfl⟩
theorem logR_trans (a b c : St) : LogR a b → LogR b c → LogR a c := by
  rintro ⟨l, hl⟩ ⟨m, hm⟩; exact ⟨m ++ l, by simp [hm, hl]⟩

theorem logR_beSet (id f) : Pres LogR (beSet id f) := fun _ => ⟨[], rfl⟩
theorem logR_removeTicker (p) : Pres LogR (removeTicker p) := by
  intro s; unfold removeTicker; show LogR s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact ⟨[], rfl⟩

macro "lp_step" : tactic => `(tactic| first
  | with_reducible exact pres_getS ⟨logR_refl, logR_trans⟩ _
  | with_reducible exact logR_beSet _ _
  | with_reducible exact logR_removeTicker _
  | with_reducible exact pres_beOf ⟨logR_refl, logR_trans⟩ _
  | with_reducible exact pres_pure logR_refl _
  | with_reducible exact pres_get logR_refl
  | (refine pres_modify (fun s => ?_); first | exact ⟨[], rfl⟩ | (split <;> exact ⟨[], rfl⟩))
  | with_reducible refine pres_bind logR_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible assumption
  | dsimp only
  | split)

theorem logR_setOos (r) : Pres LogR (setOos r) := by
  intro s; unfold setOos; show LogR s (if s.oos.isNone then _ else s)
  split <;> exact ⟨[], rfl⟩

theorem logR_getBE (p) : Pres LogR (getBE p) := by
  unfold getBE; repeat' lp_step

theorem logR_removeBlockEntity (p) : Pres LogR (removeBlockEntity p) := by
  unfold removeBlockEntity; repeat' lp_step

theorem logR_updateTicker (id) : Pres LogR (updateTicker id) := by
  unfold updateTicker; repeat' lp_step

theorem logR_setBlockEntity (id) : Pres LogR (setBlockEntity id) := by
  have := logR_updateTicker id
  unfold setBlockEntity; repeat' lp_step

/-- the ghost-log order satisfies every engine primitive hypothesis. -/
theorem logTickOK : TickOK LogR where
  refl := logR_refl
  trans := logR_trans
  setOos := logR_setOos
  writeCell := fun _ _ _ _ _ => ⟨[_], rfl⟩
  scheduleTick := fun _ _ _ _ => ⟨[_], rfl⟩
  blockEvent := fun _ _ => ⟨[_], rfl⟩
  beSet := logR_beSet
  newBE := fun _ _ _ _ _ _ _ => ⟨[_], rfl⟩
  setBlockEntity := logR_setBlockEntity
  removeBlockEntity := logR_removeBlockEntity
  updateTicker := logR_updateTicker
  removeTicker := logR_removeTicker
  getBE := logR_getBE
  upd := fun _ _ _ _ => ⟨[], rfl⟩
  clock := fun _ _ _ => ⟨[], rfl⟩
  ticks := fun _ _ => ⟨[], rfl⟩
  evs := fun _ _ => ⟨[], rfl⟩
  bet := fun _ _ _ _ => ⟨[], rfl⟩

/-- the log of `serverTick n` only grows: the old log is a suffix of the new one. -/
theorem serverTick_log_suffix (n : Nat) (s : St) : ∃ l, ((serverTick n).run s).2.log = l ++ s.log :=
  pres_serverTick logTickOK n s

theorem zeroTicks_mono_log {s s' : St} (h : LogR s s') : zeroTicks s ≤ zeroTicks s' := by
  obtain ⟨l, hl⟩ := h
  unfold zeroTicks
  rw [hl, List.filter_append, List.length_append]
  omega

/-- zero-tick counter is monotone along `serverTick`. -/
theorem zeroTicks_mono_serverTick (n : Nat) (s : St) :
    zeroTicks s ≤ zeroTicks ((serverTick n).run s).2 :=
  zeroTicks_mono_log (serverTick_log_suffix n s)

end UM
