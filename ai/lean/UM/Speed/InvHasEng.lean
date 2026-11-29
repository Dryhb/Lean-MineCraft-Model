import UM.Speed.P2KRet
import UM.Speed.InvLowEng

/-! ## (from InvHasP) -/
namespace UM.Speed
open UM

def RH (s s' : St) : Prop := Ret.HasLv s → Ret.HasLv s'

theorem rh_refl (s : St) : RH s s := fun h => h
theorem rh_trans (a b c : St) : RH a b → RH b c → RH a c := fun h k hm => k (h hm)

theorem rh_same {s s' : St} (hb : s'.bes = s.bes) (hm : s'.beMap = s.beMap) : RH s s' := by
  intro h p id h1 h2; rw [hm] at h1; rw [hb] at h2 ⊢; exact h p id h1 h2

theorem rh_updNone {s : St} (p : Pos) : RH s { s with beMap := updFun s.beMap p none } := by
  intro h q id h1 h2
  have h1' : s.beMap q = some id := by
    have h1'' : updFun s.beMap p none q = some id := h1
    unfold updFun at h1''
    by_cases e : q = p
    · rw [if_pos e] at h1''; cases h1''
    · rw [if_neg e] at h1''; exact h1''
  exact h q id h1' h2

theorem rh_beSet (id : Nat) (f : BE → BE)
    (hf : ∀ b, (f b).removed = true ∨ ((f b).hasLevel = b.hasLevel ∧ (f b).removed = b.removed)) :
    Pres RH (beSet id f) := by
  intro s hm p k h1 h2
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e] at h1 h2 ⊢
  have h1' : s.beMap p = some k := h1
  have h2' : (s.bes.modify id f)[k]!.removed = false := h2
  show ((s.bes.modify id f)[k]! : BE).hasLevel = true
  rcases modify_cases s.bes id k f with e | ⟨_, e⟩
  · rw [e] at h2' ⊢; exact hm p k h1' h2'
  · rw [e] at h2' ⊢
    rcases hf s.bes[k]! with h | ⟨ha, hb⟩
    · rw [h] at h2'; cases h2'
    · rw [ha]; exact hm p k h1' (by rw [← hb]; exact h2')

theorem rh_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : Pres RH (newBE p c m d e sc) := by
  intro s hm q k h1 h2
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [newBE_run]
  rw [e1] at h1 h2 ⊢
  have h1' : s.beMap q = some k := h1
  have h2' : (s.bes.push (nbe p c m d e sc))[k]!.removed = false := h2
  show ((s.bes.push (nbe p c m d e sc))[k]! : BE).hasLevel = true
  by_cases h : k < s.bes.size
  · rw [bes_push_get _ _ _ h] at h2' ⊢; exact hm q k h1' h2'
  · exfalso
    have hd : s.bes[k]! = default := by simp [getElem!_neg, h]
    have := hm q k h1' (by rw [hd]; rfl)
    rw [hd] at this
    exact absurd this (by decide)

set_option hygiene false in
macro "has_step" : tactic => `(tactic| first
  | with_reducible exact rh_getS _
  | with_reducible exact rh_beOf _
  | with_reducible exact rh_setOos _
  | with_reducible exact rh_beSet _ _ (fun _ => Or.inl rfl)
  | with_reducible exact rh_beSet _ _ (fun _ => Or.inr ⟨rfl, rfl⟩)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rh_refl _
  | with_reducible exact pres_get rh_refl
  | with_reducible refine pres_bind rh_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rh_refl rh_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rh_refl rh_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rh_refl rh_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rh_same rfl rfl | exact rh_updNone _ | (split <;> first | exact rh_same rfl rfl | exact rh_updNone _))
  | dsimp only
  | split)

theorem rh_getS (p : Pos) : Pres RH (getS p) := fun s => rh_refl s
theorem rh_beOf (id : Nat) : Pres RH (beOf id) := fun s => rh_refl s

theorem rh_setOos (r : String) : Pres RH (setOos r) := by
  intro s; unfold setOos; show RH s (if s.oos.isNone then _ else s)
  split
  · exact rh_same rfl rfl
  · exact rh_refl s

theorem rh_scheduleTick (a b c) : Pres RH (scheduleTick a b c) := fun s => rh_same rfl rfl
theorem rh_blockEvent (a) : Pres RH (blockEvent a) := fun s => rh_same rfl rfl
theorem rh_writeCell (a b c d) : Pres RH (writeCell a b c d) := fun s => rh_same rfl rfl

theorem rh_getBE (p) : Pres RH (getBE p) := by
  unfold getBE; repeat' has_step
theorem rh_removeTicker (p) : Pres RH (removeTicker p) := by
  intro s; unfold removeTicker; show RH s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rh_same rfl rfl
theorem rh_removeBlockEntity (p) : Pres RH (removeBlockEntity p) := by
  have := rh_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | has_step)
theorem rh_updateTicker (id) : Pres RH (updateTicker id) := by
  have := rh_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | has_step)

def Qb (id : Nat) (s : St) : Prop := Ret.HasLv s ∧ id < s.bes.size ∧ s.bes[id]!.hasLevel = true
def Rb (id : Nat) (s s' : St) : Prop := Qb id s → Qb id s'

theorem rb_refl (id) (s : St) : Rb id s s := fun h => h
theorem rb_trans (id) (a b c : St) : Rb id a b → Rb id b c → Rb id a c := fun h k hm => k (h hm)
theorem rb_same (id) {s s' : St} (hb : s'.bes = s.bes) (hm : s'.beMap = s.beMap) : Rb id s s' := by
  intro h
  exact ⟨rh_same hb hm h.1, by rw [hb]; exact h.2.1, by rw [hb]; exact h.2.2⟩

theorem rb_setMap (id : Nat) (s : St) (p : Pos) : Rb id s { s with beMap := updFun s.beMap p (some id) } := by
  intro h
  refine ⟨fun q k h1 h2 => ?_, h.2.1, h.2.2⟩
  have h1' : updFun s.beMap p (some id) q = some k := h1
  unfold updFun at h1'
  by_cases e : q = p
  · rw [if_pos e] at h1'; cases h1'; exact h.2.2
  · rw [if_neg e] at h1'; exact h.1 q k h1' h2

theorem rb_beSet (id j : Nat) (f : BE → BE) (hf : ∀ b, (f b).removed = true ∨ ((f b).hasLevel = b.hasLevel ∧ (f b).removed = b.removed))
    (hl : ∀ b, (f b).hasLevel = b.hasLevel) : Pres (Rb id) (beSet j f) := by
  intro s h
  refine ⟨rh_beSet j f hf s h.1, ?_, ?_⟩
  · have e : ((beSet j f).run s).2 = { s with bes := s.bes.modify j f } := by msimp [beSet]
    rw [e]; simp only [Array.size_modify]; exact h.2.1
  · have e : ((beSet j f).run s).2 = { s with bes := s.bes.modify j f } := by msimp [beSet]
    rw [e]
    show ((s.bes.modify j f)[id]! : BE).hasLevel = true
    rw [bes_modify_get]
    by_cases hc : j = id ∧ j < s.bes.size
    · rw [if_pos hc, hl]; exact h.2.2
    · rw [if_neg hc]; exact h.2.2

set_option hygiene false in
macro "hb_step" : tactic => `(tactic| first
  | with_reducible exact pres_pure (rb_refl _) _
  | with_reducible exact pres_get (rb_refl _)
  | with_reducible refine pres_bind (rb_trans _) ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact rb_beSet _ _ _ (fun _ => Or.inl rfl) (fun _ => rfl)
  | (refine pres_modify (fun s => ?_); first | exact rb_same _ rfl rfl | exact rb_setMap _ _ _)
  | dsimp only
  | split)

theorem rb_removeTicker (id p) : Pres (Rb id) (removeTicker p) := by
  intro s; unfold removeTicker; show Rb id s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rb_same id rfl rfl

theorem rb_updateTicker (id id') : Pres (Rb id) (updateTicker id') := by
  have := rb_removeTicker id
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | hb_step)

theorem bindP1 {α β} (A B C : St → Prop) {x : M α} {f : α → M β} (s : St) (h : A s)
    (hx : A s → B (x.run s).2) (hf : ∀ a s', B s' → C ((f a).run s').2) : C ((x >>= f).run s).2 :=
  hf _ _ (hx h)

theorem get_run_h {α} (f : St → M α) (s : St) : (get >>= f).run s = (f s).run s := rfl

theorem qb_first (id : Nat) (st : BS) (s : St) (h : Ret.HasLv s) (hid : id < s.bes.size) :
    Qb id ((beSet id fun b => { b with cached := st, hasLevel := true, removed := false }).run s).2 := by
  have e : ((beSet id fun b => { b with cached := st, hasLevel := true, removed := false }).run s).2 =
      { s with bes := s.bes.modify id fun b => { b with cached := st, hasLevel := true, removed := false } } := by
    msimp [beSet]
  rw [e]
  refine ⟨fun q k h1 h2 => ?_, by simp only [Array.size_modify]; exact hid, ?_⟩
  · have h1' : s.beMap q = some k := h1
    have h2' := h2
    show ((s.bes.modify id _)[k]! : BE).hasLevel = true
    rw [bes_modify_get] at h2' ⊢
    by_cases hc : id = k ∧ id < s.bes.size
    · rw [if_pos hc]
    · rw [if_neg hc] at h2' ⊢; exact h q k h1' h2'
  · show ((s.bes.modify id _)[id]! : BE).hasLevel = true
    rw [bes_modify_get, if_pos ⟨rfl, hid⟩]

theorem rh_setBlockEntity (id : Nat) (s : St) (h : Ret.HasLv s) (hid : id < s.bes.size) :
    Ret.HasLv ((setBlockEntity id).run s).2 := by
  unfold setBlockEntity
  rw [get_run_h]
  dsimp only
  by_cases hb : (s.get s.bes[id]!.pos).hasBE = true
  · rw [if_pos hb]
    refine bindP1 (fun s => Ret.HasLv s ∧ id < s.bes.size) (Qb id) (fun s => Ret.HasLv s) s ⟨h, hid⟩
      (fun h => qb_first id _ s h.1 h.2) (fun _ s' hq => ?_)
    exact (fun (g : Pres (Rb id) _) => (g s' hq).1) (by repeat' (first | with_reducible exact rb_updateTicker _ _ | hb_step))
  · rw [if_neg hb]; exact rh_updateTicker id s h

theorem rh_newSet {α} (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (k : Nat → M α)
    (hk : ∀ id, Pres RH (k id)) :
    Pres RH (newBE p c m d e sc >>= fun id => setBlockEntity id >>= fun _ => k id) := by
  intro s hs
  have e1 := newBE_run p c m d e sc s
  show Ret.HasLv ((k ((newBE p c m d e sc).run s).1).run ((setBlockEntity ((newBE p c m d e sc).run s).1).run ((newBE p c m d e sc).run s).2).2).2
  have hL := rh_newBE p c m d e sc s hs
  have hs' : ((newBE p c m d e sc).run s).1 < ((newBE p c m d e sc).run s).2.bes.size := by
    rw [e1]; simp
  exact hk _ _ (rh_setBlockEntity _ _ hL hs')

end UM.Speed

/-! ## (from InvHas1) -/
namespace UM.Speed
open UM

def EngH (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RH (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RH (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RH (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RH (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RH (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RH (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RH (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RH (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RH (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RH (addAndRun n a0)) ∧
    (Pres RH (runUpdates n)) ∧
    (Pres RH (innerRun n)) ∧
    (∀ a0, Pres RH (runNext n a0)) ∧
    (∀ a0 a1, Pres RH (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RH (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RH (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RH (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RH (beFinalTick n a0)) ∧
    (∀ a0, Pres RH (beTick n a0)) ∧
    (∀ a0 a1, Pres RH (blockTick n a0 a1))

theorem rh_outOfFuel {α} [Inhabited α] : Pres RH (outOfFuel : M α) :=
  pres_bind rh_trans (rh_setOos _) (fun _ => pres_pure rh_refl _)

theorem engH_zero : EngH 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rh_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rh_outOfFuel
  · rw [runUpdates.eq_1]; exact rh_outOfFuel
  · rw [innerRun.eq_1]; exact rh_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rh_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rh_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rh_outOfFuel

theorem rh_playNote (st p) : Pres RH (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rh_blockEvent _ | has_step)
theorem rh_updateShape (st p d np ns) : Pres RH (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rh_scheduleTick _ _ _ | has_step)
theorem rh_updateFromNeighbourShapes (st p) : Pres RH (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rh_refl rh_trans _ _ (fun _ _ =>
    pres_bind rh_trans (pres_bind rh_trans (pres_get rh_refl) (fun _ => pres_pure rh_refl _))
      (fun _ => rh_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rh_step" : tactic => `(tactic| first
  | with_reducible exact rh_playNote _ _
  | with_reducible exact rh_updateFromNeighbourShapes _ _
  | with_reducible exact rh_updateShape _ _ _ _ _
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
  | with_reducible exact rh_scheduleTick _ _ _
  | with_reducible exact rh_blockEvent _
  | with_reducible exact rh_writeCell _ _ _ _
  | with_reducible exact rh_getBE _
  | with_reducible exact rh_removeBlockEntity _
  | with_reducible exact rh_updateTicker _
  | with_reducible refine rh_newSet _ _ _ _ _ _ _ (fun _ => ?_)
  | has_step)


end UM.Speed

/-! ## (from InvHas3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engH_succ_0 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3 a4, Pres RH (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_1 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3, Pres RH (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_2 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3, Pres RH (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_3 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2, Pres RH (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_4 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3, Pres RH (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_5 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3 a4, Pres RH (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_6 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2, Pres RH (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_7 (n : Nat) (ih : EngH n) : (∀ a0 a1, Pres RH (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_8 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3, Pres RH (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_9 (n : Nat) (ih : EngH n) : (∀ a0, Pres RH (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

end UM.Speed

/-! ## (from InvHas4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engH_succ_10 (n : Nat) (ih : EngH n) : (Pres RH (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_11 (n : Nat) (ih : EngH n) : (Pres RH (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_12 (n : Nat) (ih : EngH n) : (∀ a0, Pres RH (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_13 (n : Nat) (ih : EngH n) : (∀ a0 a1, Pres RH (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

set_option maxHeartbeats 8000000 in
theorem engH_succ_14 (n : Nat) (ih : EngH n) : (∀ a0 a1, Pres RH (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

end UM.Speed

/-! ## (from InvHas5) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engH_succ_15 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3, Pres RH (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

end UM.Speed

/-! ## (from InvHas2) -/
namespace UM.Speed
open UM UM.Speed.X

theorem get_run_eq_has {α} (f : St → M α) (s : St) : (get >>= f).run s = (f s).run s := rfl

set_option hygiene false in
macro "rh_step3" : tactic => `(tactic| first
  | with_reducible refine pres_forIn_mem rh_refl rh_trans _ _ (fun _ _ _ => ?_)
  | rh_step)

set_option maxHeartbeats 8000000 in
theorem mbRest_has (n : Nat) (ih : EngH n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RH (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq_has]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RH _) => g s) (by repeat' rh_step) 
  · simp only [h]
    exact (fun (g : Pres RH _) => g s) (by repeat' rh_step) 
  · simp only [h]
    rw [get_run_eq_has]
    have hres := resolve_nm s p dir ext r h
    refine (fun (g : Pres RH _) => g s) ?_
    repeat' rh_step3

end UM.Speed

/-! ## (from InvHas6) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engH_succ_16 (n : Nat) (ih : EngH n) : (∀ a0 a1 a2 a3, Pres RH (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rh_trans _ _ _ ?_ (mbRest_has n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RH t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rh_refl t | exact h0 _ _ _ _ _ t
  · exact rh_refl t

end UM.Speed

/-! ## (from InvHas9) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engH_succ_19 (n : Nat) (ih : EngH n) : (∀ a0 a1, Pres RH (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rh_step

end UM.Speed

/-! ## (from InvHas7) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rh_match_has' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RH (A s f)) (hB : Pres RH B) :
    Pres RH (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engH_succ_17 (n : Nat) (ih : EngH n) : (∀ a0, Pres RH (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rh_trans (rh_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rh_refl _)
  refine pres_bind rh_trans (rh_beSet _ _ (fun _ => by first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rh_trans (rh_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rh_trans (rh_beSet _ _ (fun _ => by first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rh_trans (rh_getS _) (fun x => ?_)
  refine rh_match_has' x _ _ (fun _ _ => ?_) (pres_pure rh_refl _)
  show Pres RH (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · exact pres_bind rh_trans (pres_pure rh_refl _) (fun _ => pres_bind rh_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact pres_bind rh_trans (rh_updateFromNeighbourShapes _ _) (fun _ => pres_bind rh_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))

end UM.Speed

/-! ## (from InvHas8) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rh_match_has {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RH (A s f)) (hB : Pres RH B) :
    Pres RH (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engH_succ_18 (n : Nat) (ih : EngH n) : (∀ a0, Pres RH (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  refine pres_bind rh_trans (pres_get rh_refl) (fun s0 => ?_)
  refine pres_bind rh_trans (rh_beSet _ _ (fun _ => by first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rh_trans (rh_beOf _) (fun be => ?_)
  refine pres_ite ?_ (rh_beSet _ _ (fun _ => by first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩))
  refine pres_bind rh_trans (rh_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rh_trans (rh_beSet _ _ (fun _ => by first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rh_trans (rh_getS _) (fun x => ?_)
  refine rh_match_has x _ _ (fun _ _ => ?_) (pres_pure rh_refl _)
  refine pres_bind rh_trans (rh_updateFromNeighbourShapes _ _) (fun ns => ?_)
  refine pres_ite ?_ ?_
  · exact pres_bind rh_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h5 _ _ _ _ _)
  · exact pres_bind rh_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _)

end UM.Speed

/-! ## (from InvHas10) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engH_succ (n : Nat) (ih : EngH n) : EngH (n+1) :=
  ⟨engH_succ_0 n ih, engH_succ_1 n ih, engH_succ_2 n ih, engH_succ_3 n ih, engH_succ_4 n ih, engH_succ_5 n ih, engH_succ_6 n ih, engH_succ_7 n ih, engH_succ_8 n ih, engH_succ_9 n ih, engH_succ_10 n ih, engH_succ_11 n ih, engH_succ_12 n ih, engH_succ_13 n ih, engH_succ_14 n ih, engH_succ_15 n ih, engH_succ_16 n ih, engH_succ_17 n ih, engH_succ_18 n ih, engH_succ_19 n ih⟩

theorem engH (n : Nat) : EngH n := by
  induction n with
  | zero => exact engH_zero
  | succ n ih => exact engH_succ n ih

end UM.Speed

/-! ## (from InvHas11) -/
namespace UM.Speed
open UM

theorem rh_boundTick (n id : Nat) : Pres RH (boundTick n id) := by
  have hb : ∀ a0, Pres RH (beTick n a0) := fun a0 => (engH n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | has_step)

theorem rh_tbody (n w kept) : Pres RH (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rh_boundTick n _ | has_step)

theorem ph1_rh (n : Nat) : Pres RH (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RH (blockTick n a0 a1) := fun a0 a1 =>
    (engH n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | has_step)

theorem ph2_rh (n : Nat) : Pres RH (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rh_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RH (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engH k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | has_step)

theorem ph3_rh (n : Nat) : Pres RH (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rh_refl rh_trans l ([] : List Nat) (f := tbody n) (fun w k => rh_tbody n w k)
  repeat' (first | with_reducible exact this _ | has_step)


def HasLvPhases : Prop :=
  (∀ n s, Ret.HasLv s → (ph1 n s).oos = none → Ret.HasLv (ph1 n s)) ∧
  (∀ n s, Ret.HasLv s → (ph2 n s).oos = none → Ret.HasLv (ph2 n s)) ∧
  (∀ n s, Ret.HasLv s → (ph3 n s).oos = none → Ret.HasLv (ph3 n s))

theorem hasLvPhases : HasLvPhases :=
  ⟨fun n s h _ => ph1_rh n s h, fun n s h _ => ph2_rh n s h, fun n s h _ => ph3_rh n s h⟩

theorem hasLvEvent : HasLvEvent := fun k st p b0 b1 s h _ =>
  (engH k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s h

theorem lowEvent' : LowEvent' := fun k st p b0 b1 s h ho =>
  ⟨lowEvent k st p b0 b1 s h.1 ho, hasLvEvent k st p b0 b1 s h.2 ho⟩

end UM.Speed
