import UM.Speed.InvLow
import UM.Speed.InvPresMv2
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
