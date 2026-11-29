import UM.Speed.InvLow
import UM.Speed.InvMove

/-! ## (from InvLowP) -/
namespace UM.Speed
open UM

def RL (s s' : St) : Prop := LowOK s → LowOK s'

theorem rl_refl (s : St) : RL s s := fun h => h
theorem rl_trans (a b c : St) : RL a b → RL b c → RL a c := fun h k hm => k (h hm)

theorem rl_same {s s' : St} (h : s'.bes = s.bes) : RL s s' := by
  intro hm id hid; rw [h]; rw [h] at hid; exact hm id hid

theorem modLow (a : Array BE) (i j : Nat) (f : BE → BE)
    (hf : ∀ b, (f b).removed = true ∨ ((f b).removed = b.removed ∧ (f b).progressO = b.progressO)) :
    (a.modify i f)[j]!.removed = false → a[j]!.removed = false ∧ (a.modify i f)[j]!.progressO = a[j]!.progressO := by
  intro h
  rcases modify_cases a i j f with e | ⟨_, e⟩
  · rw [e] at h ⊢; exact ⟨h, rfl⟩
  · rw [e] at h ⊢
    rcases hf a[j]! with h1 | ⟨h1, h2⟩
    · rw [h1] at h; cases h
    · exact ⟨by rw [← h1]; exact h, h2⟩

theorem rl_beSet (id : Nat) (f : BE → BE)
    (hf : ∀ b, (f b).removed = true ∨ ((f b).removed = b.removed ∧ (f b).progressO = b.progressO)) :
    Pres RL (beSet id f) := by
  intro s hm j hj hr
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e] at hj hr ⊢
  simp only [Array.size_modify] at hj
  obtain ⟨h1, h2⟩ := modLow s.bes id j f hf hr
  show ((s.bes.modify id f)[j]! : BE).progressO ≤ 1
  rw [h2]; exact hm j hj h1

theorem rl_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RL (newBE p c m d e sc) := by
  intro s hm j hj hr
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [newBE_run]
  rw [e1] at hj hr ⊢
  show ((s.bes.push (nbe p c m d e sc))[j]! : BE).progressO ≤ 1
  simp only [Array.size_push] at hj
  by_cases h : j < s.bes.size
  · rw [bes_push_get _ _ _ h]; rw [bes_push_get _ _ _ h] at hr; exact hm j h hr
  · have : j = s.bes.size := by omega
    subst this; rw [bes_push_last]; show 0 ≤ 1; omega

theorem rl_getS (p : Pos) : Pres RL (getS p) := fun s => rl_refl s
theorem rl_beOf (id : Nat) : Pres RL (beOf id) := fun s => rl_refl s

theorem rl_setOos (r : String) : Pres RL (setOos r) := by
  intro s; unfold setOos; show RL s (if s.oos.isNone then _ else s)
  split
  · exact rl_same rfl
  · exact rl_refl s

theorem rl_scheduleTick (a b c) : Pres RL (scheduleTick a b c) := fun s => rl_same rfl
theorem rl_blockEvent (a) : Pres RL (blockEvent a) := fun s => rl_same rfl
theorem rl_writeCell (a b c d) : Pres RL (writeCell a b c d) := fun s => rl_same rfl

set_option hygiene false in
macro "low_step" : tactic => `(tactic| first
  | with_reducible exact rl_getS _
  | with_reducible exact rl_beOf _
  | with_reducible exact rl_setOos _
  | with_reducible exact rl_beSet _ _ (fun _ => Or.inl rfl)
  | with_reducible exact rl_beSet _ _ (fun _ => Or.inr ⟨rfl, rfl⟩)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rl_refl _
  | with_reducible exact pres_get rl_refl
  | with_reducible refine pres_bind rl_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rl_refl rl_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rl_refl rl_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rl_refl rl_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rl_same rfl | (split <;> exact rl_same rfl))
  | dsimp only
  | split)

theorem rl_getBE (p) : Pres RL (getBE p) := by
  unfold getBE; repeat' low_step
theorem rl_removeTicker (p) : Pres RL (removeTicker p) := by
  intro s; unfold removeTicker; show RL s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rl_same rfl
theorem rl_removeBlockEntity (p) : Pres RL (removeBlockEntity p) := by
  have := rl_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | low_step)
theorem rl_updateTicker (id) : Pres RL (updateTicker id) := by
  have := rl_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | low_step)

/-! ## setBlockEntity on a BE with progressO ≤ 1 (the BE just created by newBE) -/

def RLi (id : Nat) (s s' : St) : Prop :=
  (LowOK s ∧ s.bes[id]!.progressO ≤ 1) → (LowOK s' ∧ s'.bes[id]!.progressO ≤ 1)

theorem rli_refl (id) (s : St) : RLi id s s := fun h => h
theorem rli_trans (id) (a b c : St) : RLi id a b → RLi id b c → RLi id a c := fun h k hm => k (h hm)
theorem rli_same (id) {s s' : St} (h : s'.bes = s.bes) : RLi id s s' := by
  intro hm
  exact ⟨fun j hj hr => by rw [h] at hj hr ⊢; exact hm.1 j hj hr, by rw [h]; exact hm.2⟩

theorem rli_beSet (id j : Nat) (f : BE → BE)
    (hf : ∀ b, (f b).progressO = b.progressO ∧ ((f b).removed = true ∨ (f b).removed = b.removed)) :
    Pres (RLi id) (beSet j f) := by
  intro s ⟨hm, hp⟩
  have e : ((beSet j f).run s).2 = { s with bes := s.bes.modify j f } := by msimp [beSet]
  rw [e]
  refine ⟨fun k hk hr => ?_, ?_⟩
  · simp only [Array.size_modify] at hk
    obtain ⟨h1, h2⟩ := modLow s.bes j k f (fun b => by
      rcases (hf b).2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, (hf b).1⟩) hr
    show ((s.bes.modify j f)[k]! : BE).progressO ≤ 1
    rw [h2]; exact hm k hk h1
  · show ((s.bes.modify j f)[id]! : BE).progressO ≤ 1
    rcases modify_cases s.bes j id f with e | ⟨_, e⟩
    · rw [e]; exact hp
    · rw [e, (hf _).1]; exact hp

theorem rli_beSet_id (id : Nat) (f : BE → BE) (hf : ∀ b, (f b).progressO = b.progressO) :
    Pres (RLi id) (beSet id f) := by
  intro s ⟨hm, hp⟩
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e]
  refine ⟨fun k hk hr => ?_, ?_⟩
  · simp only [Array.size_modify] at hk
    show ((s.bes.modify id f)[k]! : BE).progressO ≤ 1
    rw [bes_modify_get] at hr ⊢
    by_cases hc : id = k ∧ id < s.bes.size
    · rw [if_pos hc, hf]; rw [← hc.1]; exact hp
    · rw [if_neg hc] at hr ⊢; exact hm k hk hr
  · show ((s.bes.modify id f)[id]! : BE).progressO ≤ 1
    rcases modify_cases s.bes id id f with e | ⟨_, e⟩
    · rw [e]; exact hp
    · rw [e, hf]; exact hp

theorem rli_removeTicker (id p) : Pres (RLi id) (removeTicker p) := by
  intro s; unfold removeTicker; show RLi id s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rli_same id rfl
set_option hygiene false in
macro "lowi_step" : tactic => `(tactic| first
  | with_reducible exact pres_pure (rli_refl _) _
  | with_reducible exact pres_get (rli_refl _)
  | with_reducible refine pres_bind (rli_trans _) ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact rli_beSet _ _ _ (fun _ => ⟨rfl, Or.inl rfl⟩)
  | with_reducible exact rli_beSet _ _ _ (fun _ => ⟨rfl, Or.inr rfl⟩)
  | (refine pres_modify (fun s => ?_); first | exact rli_same _ rfl | (split <;> exact rli_same _ rfl))
  | dsimp only
  | split)

theorem rli_updateTicker (id' id) : Pres (RLi id') (updateTicker id) := by
  have := rli_removeTicker id'
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | lowi_step)

theorem rli_setBlockEntity (id : Nat) : Pres (RLi id) (setBlockEntity id) := by
  have := rli_updateTicker id id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | with_reducible exact rli_beSet_id _ _ (fun _ => rfl) | lowi_step)

theorem rl_newSet {α} (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (k : Nat → M α)
    (hk : ∀ id, Pres RL (k id)) :
    Pres RL (newBE p c m d e sc >>= fun id => setBlockEntity id >>= fun _ => k id) := by
  intro s hs
  have e1 := newBE_run p c m d e sc s
  show LowOK ((k ((newBE p c m d e sc).run s).1).run ((setBlockEntity ((newBE p c m d e sc).run s).1).run ((newBE p c m d e sc).run s).2).2).2
  have hL := rl_newBE p c m d e sc s hs
  have hP : ((newBE p c m d e sc).run s).2.bes[((newBE p c m d e sc).run s).1]!.progressO ≤ 1 := by
    rw [e1]; show ((s.bes.push (nbe p c m d e sc))[s.bes.size]! : BE).progressO ≤ 1
    rw [bes_push_last]; show 0 ≤ 1; omega
  have h2 := rli_setBlockEntity ((newBE p c m d e sc).run s).1 ((newBE p c m d e sc).run s).2 ⟨hL, hP⟩
  exact hk _ _ h2.1

/-! ## "LowOK except at id": the transient state inside beTick / beFinalTick -/

def LowEx (id : Nat) (s : St) : Prop :=
  ∀ j, j < s.bes.size → s.bes[j]!.removed = false → j ≠ id → s.bes[j]!.progressO ≤ 1

def RX (id : Nat) (s s' : St) : Prop := LowEx id s → LowEx id s'

theorem rx_refl (id) (s : St) : RX id s s := fun h => h
theorem rx_trans (id) (a b c : St) : RX id a b → RX id b c → RX id a c := fun h k hm => k (h hm)
theorem rx_same (id) {s s' : St} (h : s'.bes = s.bes) : RX id s s' := by
  intro hm j hj hr hne; rw [h] at hj hr ⊢; exact hm j hj hr hne

theorem rx_beSet (id j : Nat) (f : BE → BE) (hf : ∀ b, (f b).removed = true) : Pres (RX id) (beSet j f) := by
  intro s hm k hk hr hne
  have e : ((beSet j f).run s).2 = { s with bes := s.bes.modify j f } := by msimp [beSet]
  rw [e] at hk hr ⊢
  simp only [Array.size_modify] at hk
  obtain ⟨h1, h2⟩ := modLow s.bes j k f (fun b => Or.inl (hf b)) hr
  show ((s.bes.modify j f)[k]! : BE).progressO ≤ 1
  rw [h2]; exact hm k hk h1 hne

theorem rx_removeTicker (id p) : Pres (RX id) (removeTicker p) := by
  intro s; unfold removeTicker; show RX id s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rx_same id rfl

set_option hygiene false in
macro "lowx_step" : tactic => `(tactic| first
  | with_reducible exact pres_pure (rx_refl _) _
  | with_reducible exact pres_get (rx_refl _)
  | with_reducible refine pres_bind (rx_trans _) ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact rx_beSet _ _ _ (fun _ => rfl)
  | (refine pres_modify (fun s => ?_); first | exact rx_same _ rfl | (split <;> exact rx_same _ rfl))
  | dsimp only
  | split)

theorem rx_removeBlockEntity (id p) : Pres (RX id) (removeBlockEntity p) := by
  have := rx_removeTicker id p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | lowx_step)

theorem bindP {α β} (A B C : St → Prop) {x : M α} {f : α → M β}
    (hx : ∀ s, A s → B (x.run s).2) (hf : ∀ a s, B s → C ((f a).run s).2) :
    ∀ s, A s → C ((x >>= f).run s).2 := fun s h => hf _ _ (hx s h)

theorem lowEx_beSet (id : Nat) (f : BE → BE) : ∀ s, LowOK s → LowEx id ((beSet id f).run s).2 := by
  intro s hm j hj hr hne
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e] at hj hr ⊢
  simp only [Array.size_modify] at hj
  show ((s.bes.modify id f)[j]! : BE).progressO ≤ 1
  rw [bes_modify_get] at hr ⊢
  have hc : ¬ (id = j ∧ id < s.bes.size) := fun h => hne h.1.symm
  rw [if_neg hc] at hr ⊢; exact hm j hj hr

theorem lowOK_set_removed (id : Nat) : ∀ s, LowEx id s →
    LowOK ((beSet id (fun b => { b with removed := true })).run s).2 := by
  intro s hm j hj hr
  have e : ((beSet id (fun b => { b with removed := true })).run s).2 = { s with bes := s.bes.modify id (fun b => { b with removed := true }) } := by msimp [beSet]
  rw [e] at hj hr ⊢
  simp only [Array.size_modify] at hj
  show ((s.bes.modify id _)[j]! : BE).progressO ≤ 1
  rw [bes_modify_get] at hr ⊢
  by_cases hc : id = j ∧ id < s.bes.size
  · rw [if_pos hc] at hr; cases hr
  · rw [if_neg hc] at hr ⊢; exact hm j hj hr (fun h => hc ⟨h.symm, h ▸ hj⟩)

theorem lowOK_of_ex (id : Nat) (s : St) (h : LowEx id s) (hc : ¬ s.bes[id]!.progressO ≥ 2) : LowOK s := by
  intro j hj hr
  by_cases e : j = id
  · subst e; omega
  · exact h j hj hr e

theorem bind_beOf {β} (id : Nat) (f : BE → M β) (s : St) : ((beOf id >>= f).run s) = (f s.bes[id]!).run s := rfl

end UM.Speed

/-! ## (from InvLow1) -/
namespace UM.Speed
open UM

def EngL (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RL (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RL (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RL (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RL (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RL (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RL (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RL (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RL (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RL (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RL (addAndRun n a0)) ∧
    (Pres RL (runUpdates n)) ∧
    (Pres RL (innerRun n)) ∧
    (∀ a0, Pres RL (runNext n a0)) ∧
    (∀ a0 a1, Pres RL (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RL (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RL (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RL (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RL (beFinalTick n a0)) ∧
    (∀ a0, Pres RL (beTick n a0)) ∧
    (∀ a0 a1, Pres RL (blockTick n a0 a1))

theorem rl_outOfFuel {α} [Inhabited α] : Pres RL (outOfFuel : M α) :=
  pres_bind rl_trans (rl_setOos _) (fun _ => pres_pure rl_refl _)

theorem engL_zero : EngL 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rl_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rl_outOfFuel
  · rw [runUpdates.eq_1]; exact rl_outOfFuel
  · rw [innerRun.eq_1]; exact rl_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rl_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rl_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rl_outOfFuel

theorem rl_playNote (st p) : Pres RL (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rl_blockEvent _ | low_step)
theorem rl_updateShape (st p d np ns) : Pres RL (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rl_scheduleTick _ _ _ | low_step)
theorem rl_updateFromNeighbourShapes (st p) : Pres RL (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rl_refl rl_trans _ _ (fun _ _ =>
    pres_bind rl_trans (pres_bind rl_trans (pres_get rl_refl) (fun _ => pres_pure rl_refl _))
      (fun _ => rl_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rl_step" : tactic => `(tactic| first
  | with_reducible exact rl_playNote _ _
  | with_reducible exact rl_updateFromNeighbourShapes _ _
  | with_reducible exact rl_updateShape _ _ _ _ _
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
  | with_reducible exact rl_scheduleTick _ _ _
  | with_reducible exact rl_blockEvent _
  | with_reducible exact rl_writeCell _ _ _ _
  | with_reducible exact rl_getBE _
  | with_reducible exact rl_removeBlockEntity _
  | with_reducible exact rl_updateTicker _
  | with_reducible refine rl_newSet _ _ _ _ _ _ _ (fun _ => ?_)
  | low_step)


end UM.Speed

/-! ## (from InvLow3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engL_succ_0 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3 a4, Pres RL (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_1 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_2 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_3 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2, Pres RL (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_4 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_5 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3 a4, Pres RL (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_6 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2, Pres RL (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_7 (n : Nat) (ih : EngL n) : (∀ a0 a1, Pres RL (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_8 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_9 (n : Nat) (ih : EngL n) : (∀ a0, Pres RL (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

end UM.Speed

/-! ## (from InvLow4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engL_succ_10 (n : Nat) (ih : EngL n) : (Pres RL (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_11 (n : Nat) (ih : EngL n) : (Pres RL (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_12 (n : Nat) (ih : EngL n) : (∀ a0, Pres RL (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_13 (n : Nat) (ih : EngL n) : (∀ a0 a1, Pres RL (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_14 (n : Nat) (ih : EngL n) : (∀ a0 a1, Pres RL (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

end UM.Speed

/-! ## (from InvLow5) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engL_succ_15 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

end UM.Speed

/-! ## (from InvLow2) -/
namespace UM.Speed
open UM UM.Speed.X

theorem get_run_eq_low {α} (f : St → M α) (s : St) : (get >>= f).run s = (f s).run s := rfl

set_option hygiene false in
macro "rl_step3" : tactic => `(tactic| first
  | with_reducible refine pres_forIn_mem rl_refl rl_trans _ _ (fun _ _ _ => ?_)
  | rl_step)

set_option maxHeartbeats 8000000 in
theorem mbRest_low (n : Nat) (ih : EngL n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RL (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq_low]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RL _) => g s) (by repeat' rl_step) 
  · simp only [h]
    exact (fun (g : Pres RL _) => g s) (by repeat' rl_step) 
  · simp only [h]
    rw [get_run_eq_low]
    have hres := resolve_nm s p dir ext r h
    refine (fun (g : Pres RL _) => g s) ?_
    repeat' rl_step3

end UM.Speed

/-! ## (from InvLow6) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engL_succ_16 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rl_trans _ _ _ ?_ (mbRest_low n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RL t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rl_refl t | exact h0 _ _ _ _ _ t
  · exact rl_refl t

end UM.Speed

/-! ## (from InvLow9) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engL_succ_19 (n : Nat) (ih : EngL n) : (∀ a0 a1, Pres RL (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

end UM.Speed

/-! ## (from InvLow7) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rl_match_low' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RL (A s f)) (hB : Pres RL B) :
    Pres RL (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engL_succ_17 (n : Nat) (ih : EngL n) : (∀ a0, Pres RL (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  intro s hs
  rw [bind_beOf]
  split
  · rename_i hc
    refine bindP LowOK (LowEx id) LowOK (fun s h => lowEx_beSet id _ s h) (fun _ s2 h2 => ?_) s hs
    refine bindP (LowEx id) (LowEx id) LowOK (fun s h => rx_removeBlockEntity id _ s h) (fun _ s3 h3 => ?_) s2 h2
    refine bindP (LowEx id) LowOK LowOK (fun s h => lowOK_set_removed id s h) (fun _ s4 h4 => ?_) s3 h3
    refine (fun (g : Pres RL _) => g s4 h4) ?_
    refine pres_bind rl_trans (rl_getS _) (fun x => ?_)
    refine rl_match_low' x _ _ (fun _ _ => ?_) (pres_pure rl_refl _)
    show Pres RL (if s.bes[id]!.source = true then _ else _)
    refine pres_ite ?_ ?_
    · exact pres_bind rl_trans (pres_pure rl_refl _) (fun _ => pres_bind rl_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
    · exact pres_bind rl_trans (rl_updateFromNeighbourShapes _ _) (fun _ => pres_bind rl_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact hs

end UM.Speed

/-! ## (from InvLow8) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rl_match_low {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RL (A s f)) (hB : Pres RL B) :
    Pres RL (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engL_succ_18 (n : Nat) (ih : EngL n) : (∀ a0, Pres RL (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  intro s hs
  refine bindP LowOK LowOK LowOK (x := (get : M St)) (fun s h => h) (fun s0 s' h1 => ?_) s hs
  refine bindP LowOK (LowEx id) LowOK (fun s h => lowEx_beSet id _ s h) (fun _ s2 h2 => ?_) s' h1
  rw [bind_beOf]
  by_cases hc : s2.bes[id]!.progressO ≥ 2
  · rw [if_pos hc]
    refine bindP (LowEx id) (LowEx id) LowOK (fun s h => rx_removeBlockEntity id _ s h) (fun _ s3 h3 => ?_) s2 h2
    refine bindP (LowEx id) LowOK LowOK (fun s h => lowOK_set_removed id s h) (fun _ s4 h4 => ?_) s3 h3
    refine (fun (g : Pres RL _) => g s4 h4) ?_
    refine pres_bind rl_trans (rl_getS _) (fun x => ?_)
    refine rl_match_low x _ _ (fun _ _ => ?_) (pres_pure rl_refl _)
    refine pres_bind rl_trans (rl_updateFromNeighbourShapes _ _) (fun ns => ?_)
    refine pres_ite ?_ ?_
    · exact pres_bind rl_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h5 _ _ _ _ _)
    · exact pres_bind rl_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _)
  · rw [if_neg hc]
    exact rl_beSet id (fun b => { b with progress := min (b.progress + 1) 2 }) (fun _ => Or.inr ⟨rfl, rfl⟩) s2 (lowOK_of_ex id s2 h2 hc)

end UM.Speed

/-! ## (from InvLow10) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engL_succ (n : Nat) (ih : EngL n) : EngL (n+1) :=
  ⟨engL_succ_0 n ih, engL_succ_1 n ih, engL_succ_2 n ih, engL_succ_3 n ih, engL_succ_4 n ih, engL_succ_5 n ih, engL_succ_6 n ih, engL_succ_7 n ih, engL_succ_8 n ih, engL_succ_9 n ih, engL_succ_10 n ih, engL_succ_11 n ih, engL_succ_12 n ih, engL_succ_13 n ih, engL_succ_14 n ih, engL_succ_15 n ih, engL_succ_16 n ih, engL_succ_17 n ih, engL_succ_18 n ih, engL_succ_19 n ih⟩

theorem engL (n : Nat) : EngL n := by
  induction n with
  | zero => exact engL_zero
  | succ n ih => exact engL_succ n ih

end UM.Speed

/-! ## (from InvLow11) -/
namespace UM.Speed
open UM

theorem rl_boundTick (n id : Nat) : Pres RL (boundTick n id) := by
  have hb : ∀ a0, Pres RL (beTick n a0) := fun a0 => (engL n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | low_step)

theorem rl_tbody (n w kept) : Pres RL (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rl_boundTick n _ | low_step)

theorem ph1_rl (n : Nat) : Pres RL (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RL (blockTick n a0 a1) := fun a0 a1 =>
    (engL n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | low_step)

theorem ph2_rl (n : Nat) : Pres RL (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rl_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RL (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engL k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | low_step)

theorem ph3_rl (n : Nat) : Pres RL (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rl_refl rl_trans l ([] : List Nat) (f := tbody n) (fun w k => rl_tbody n w k)
  repeat' (first | with_reducible exact this _ | low_step)


theorem lowPhases : LowPhases :=
  ⟨fun n s h _ => ph1_rl n s h, fun n s h _ => ph2_rl n s h, fun n s h _ => ph3_rl n s h⟩

theorem lowEvent : LowEvent := fun k st p b0 b1 s h _ =>
  (engL k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s h

end UM.Speed
