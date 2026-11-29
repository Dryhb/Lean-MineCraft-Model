import UM.Speed.P2KFinal
import UM.Speed.InvLow11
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
