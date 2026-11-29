import UM.Speed.InvMove
import UM.Speed.DefsR

/-! UM.Speed.InvSlimeA : slime/honey-freeness of the view (SlimeFreeS) is an engine invariant.
    Strengthened invariant `QS`: no world cell is slime/honey and no block entity (live or dead) carries
    slime/honey as its `moved` block. -/
namespace UM.Speed
open UM UM.Speed.X

abbrev SFb (b : BS) : Prop := b ≠ .slime ∧ b ≠ .honey

def QS (s : St) : Prop := (∀ p, SFb (s.world p)) ∧ (∀ id, id < s.bes.size → SFb ((s.bes[id]! : BE).moved))

def RS (s s' : St) : Prop := QS s → QS s'

theorem sfb_default : SFb (default : BS) := by decide

theorem qs_be {s : St} (h : QS s) (id : Nat) : SFb ((s.bes[id]! : BE).moved) := by
  by_cases hi : id < s.bes.size
  · exact h.2 id hi
  · have : s.bes[id]! = (default : BE) := by simp [getElem!_neg, hi]
    rw [this]; exact sfb_default

theorem qs_view {s : St} (h : QS s) : SlimeFreeS s := by
  intro p
  have hw := h.1 p
  unfold View.blk
  show (match s.world p with
    | .moving .. => match (s.beAt p).map BE.v with | some b => b.moved | none => .air
    | st => st) ≠ .slime ∧ (match s.world p with
    | .moving .. => match (s.beAt p).map BE.v with | some b => b.moved | none => .air
    | st => st) ≠ .honey
  split
  · split
    · rename_i b hb
      obtain ⟨be, hbe, hbv⟩ := Option.map_eq_some_iff.1 hb
      subst hbv
      have : SFb be.moved := by
        unfold St.beAt at hbe
        split at hbe
        · rename_i id _
          split at hbe
          · cases hbe
          · cases hbe; exact qs_be h id
        · cases hbe
      exact this
    · exact ⟨by decide, by decide⟩
  · exact hw

theorem rs_refl (s : St) : RS s s := fun h => h
theorem rs_trans (a b c : St) : RS a b → RS b c → RS a c := fun h k hm => k (h hm)

theorem rs_same {s s' : St} (h : s'.bes = s.bes) (hw : s'.world = s.world) : RS s s' := by
  intro hq
  exact ⟨fun p => by rw [hw]; exact hq.1 p, by rw [h]; exact hq.2⟩

theorem rs_beSet (id : Nat) (f : BE → BE) (hf : ∀ b, (f b).moved = b.moved) : Pres RS (beSet id f) := by
  intro s hq
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e]
  refine ⟨hq.1, fun j hj => ?_⟩
  simp only [Array.size_modify] at hj
  rcases modify_cases s.bes id j f with h | ⟨_, h⟩
  · show SFb ((s.bes.modify id f)[j]! : BE).moved
    rw [h]; exact hq.2 j hj
  · show SFb ((s.bes.modify id f)[j]! : BE).moved
    rw [h, hf]; exact hq.2 j hj

theorem rs_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (hm : SFb m) :
    Pres RS (newBE p c m d e sc) := by
  intro s hq
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [newBE_run]
  rw [e1]
  refine ⟨hq.1, fun j hj => ?_⟩
  show SFb ((s.bes.push (nbe p c m d e sc))[j]! : BE).moved
  simp only [Array.size_push] at hj
  by_cases h : j < s.bes.size
  · rw [bes_push_get _ _ _ h]; exact hq.2 j h
  · have : j = s.bes.size := by omega
    subst this; rw [bes_push_last]; exact hm

theorem rs_getS (p : Pos) : Pres RS (getS p) := fun s => rs_refl s
theorem rs_beOf (id : Nat) : Pres RS (beOf id) := fun s => rs_refl s

theorem rs_setOos (r : String) : Pres RS (setOos r) := by
  intro s; unfold setOos; show RS s (if s.oos.isNone then _ else s)
  split
  · exact rs_same rfl rfl
  · exact rs_refl s

theorem rs_scheduleTick (a b c) : Pres RS (scheduleTick a b c) := fun s => rs_same rfl rfl
theorem rs_blockEvent (a) : Pres RS (blockEvent a) := fun s => rs_same rfl rfl
theorem rs_writeCell (site : Site) (p : Pos) (old new : BS) (h : SFb new) : Pres RS (writeCell site p old new) := by
  intro s hq
  refine ⟨fun q => ?_, hq.2⟩
  show SFb (updFun s.world p new q)
  unfold updFun; split
  · exact h
  · exact hq.1 q

theorem pres_bindV {α β} {V : α → Prop} {x : M α} {f : α → M β} (hx : Pres RS x)
    (hv : ∀ s, QS s → V (x.run s).1) (hf : ∀ a, V a → Pres RS (f a)) : Pres RS (x >>= f) :=
  fun s hq => hf (x.run s).1 (hv s hq) (x.run s).2 (hx s hq)

set_option hygiene false in
macro "rs_mv" : tactic => `(tactic| first
  | with_reducible exact rs_getS _
  | with_reducible exact rs_beOf _
  | with_reducible exact rs_setOos _
  | with_reducible exact rs_beSet _ _ (fun _ => rfl)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rs_refl _
  | with_reducible exact pres_get rs_refl
  | with_reducible refine pres_bind rs_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rs_refl rs_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rs_refl rs_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rs_refl rs_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rs_same rfl rfl | (split <;> exact rs_same rfl rfl))
  | dsimp only
  | split)

theorem rs_getBE (p) : Pres RS (getBE p) := by
  unfold getBE; repeat' rs_mv
theorem rs_removeTicker (p) : Pres RS (removeTicker p) := by
  intro s; unfold removeTicker; show RS s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rs_same rfl rfl
theorem rs_removeBlockEntity (p) : Pres RS (removeBlockEntity p) := by
  have := rs_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | rs_mv)
theorem rs_updateTicker (id) : Pres RS (updateTicker id) := by
  have := rs_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | rs_mv)
theorem rs_setBlockEntity (id) : Pres RS (setBlockEntity id) := by
  have := rs_updateTicker id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | rs_mv)

/-! value facts -/
theorem sf_get {s : St} (h : QS s) (p : Pos) : SFb (s.get p) := h.1 p
theorem sf_beOf {s : St} (h : QS s) (id : Nat) : SFb (((beOf id).run s).1).moved := qs_be h id

theorem updateShape_val (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (s : St) :
    ((updateShape st p d np ns).run s).1 = st ∨ ((updateShape st p d np ns).run s).1 = .air ∨
    ∃ i k pw, ((updateShape st p d np ns).run s).1 = .noteBlock i k pw := by
  unfold updateShape
  cases st <;> (try (rename_i pw; cases pw)) <;>
    simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure]
  all_goals (try split)
  all_goals simp [StateT.run, bind, StateT.bind, pure, StateT.pure, scheduleTick, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem sf_updateShape (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (hs : SFb st) (s : St) :
    SFb (((updateShape st p d np ns).run s).1) := by
  rcases updateShape_val st p d np ns s with h | h | ⟨i, k, pw, h⟩
  · rw [h]; exact hs
  · rw [h]; exact ⟨by decide, by decide⟩
  · rw [h]; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

theorem sf_ufns_aux (p : Pos) (l : List Dir) : ∀ (acc : BS) (s : St), SFb acc →
    SFb (((l.foldlM (fun acc d => do
      let np := p.rel d
      updateShape acc p d np (← getS np)) acc : M BS).run s).1) := by
  induction l with
  | nil => intro acc s h; exact h
  | cons d l ih =>
    intro acc s h
    rw [List.foldlM_cons, bind_run]
    exact ih _ _ (sf_updateShape acc p d (p.rel d) (s.get (p.rel d)) h s)

theorem sf_ufns (st : BS) (p : Pos) (hs : SFb st) (s : St) :
    SFb (((updateFromNeighbourShapes st p).run s).1) :=
  sf_ufns_aux p shapeOrder st s hs

theorem rs_updateShape (st p d np ns) : Pres RS (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rs_scheduleTick _ _ _ | rs_mv)
theorem rs_updateFromNeighbourShapes (st p) : Pres RS (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rs_refl rs_trans _ _ (fun _ _ =>
    pres_bind rs_trans (pres_bind rs_trans (pres_get rs_refl) (fun _ => pres_pure rs_refl _))
      (fun _ => rs_updateShape _ _ _ _ _))
theorem rs_playNote (st p) : Pres RS (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rs_blockEvent _ | rs_mv)


def EngS (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, SFb a2 → Pres RS (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, SFb a2 → Pres RS (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RS (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RS (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RS (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, SFb a1 → Pres RS (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RS (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RS (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RS (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RS (addAndRun n a0)) ∧
    (Pres RS (runUpdates n)) ∧
    (Pres RS (innerRun n)) ∧
    (∀ a0, Pres RS (runNext n a0)) ∧
    (∀ a0 a1, Pres RS (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RS (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RS (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RS (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RS (beFinalTick n a0)) ∧
    (∀ a0, Pres RS (beTick n a0)) ∧
    (∀ a0 a1, Pres RS (blockTick n a0 a1))

theorem rs_outOfFuel {α} [Inhabited α] : Pres RS (outOfFuel : M α) :=
  pres_bind rs_trans (rs_setOos _) (fun _ => pres_pure rs_refl _)

theorem engS_zero : EngS 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4 _; rw [setBlock.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2 a3 _; rw [chunkSet.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2 a3 a4 _; rw [updateOrDestroy.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rs_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rs_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rs_outOfFuel
  · rw [runUpdates.eq_1]; exact rs_outOfFuel
  · rw [innerRun.eq_1]; exact rs_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rs_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rs_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rs_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rs_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rs_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rs_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rs_outOfFuel

set_option hygiene false in
macro "sf_tac" : tactic => `(tactic| first | assumption | (simp only [SFb]; done) | (refine ⟨?_, ?_⟩ <;> intro h <;> cases h <;> done) | (simp [SFb]; done))

set_option hygiene false in
macro "rs_step" : tactic => `(tactic| first
  | (with_reducible refine pres_bindV (V := SFb) (rs_getS _) (by with_unfolding_all exact fun s hq => sf_get hq _) (fun _ hv => ?_))
  | (with_reducible refine pres_bindV (V := fun be : BE => SFb be.moved) (rs_beOf _) (by with_unfolding_all exact fun s hq => sf_beOf hq _) (fun _ hv => ?_))
  | (with_reducible refine pres_bindV (V := SFb) (rs_updateFromNeighbourShapes _ _) (by with_unfolding_all exact fun s hq => sf_ufns _ _ (by assumption) s) (fun _ hv => ?_))
  | (with_reducible refine pres_bindV (V := SFb) (rs_updateShape _ _ _ _ _) (by with_unfolding_all exact fun s hq => sf_updateShape _ _ _ _ _ (by assumption) s) (fun _ hv => ?_))
  | with_reducible exact rs_playNote _ _
  | with_reducible exact rs_updateFromNeighbourShapes _ _
  | with_reducible exact rs_updateShape _ _ _ _ _
  | with_reducible exact h0 _ _ _ _ _ (by sf_tac)
  | with_reducible exact h1 _ _ _ _ (by sf_tac)
  | with_reducible exact h2 _ _ _ _
  | with_reducible exact h3 _ _ _
  | with_reducible exact h4 _ _ _ _
  | with_reducible exact h5 _ _ _ _ _ (by sf_tac)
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
  | with_reducible exact rs_scheduleTick _ _ _
  | with_reducible exact rs_blockEvent _
  | with_reducible exact rs_writeCell _ _ _ _ (by sf_tac)
  | with_reducible exact rs_getBE _
  | with_reducible exact rs_removeBlockEntity _
  | with_reducible exact rs_setBlockEntity _
  | with_reducible exact rs_updateTicker _
  | exact rs_newBE _ _ _ _ _ _ (by sf_tac)
  | rs_mv)


end UM.Speed

/-! ## (from InvPresMv2B) -/
namespace UM.Speed
open UM UM.Speed.X

theorem shape_sf' {l : List Pos} {g : Pos → BS} (hres : ∀ q ∈ l, SFb (g q)) {x : Pos × BS}
    (hx : x ∈ l.zip (l.map g)) : SFb x.2 := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | h
    · exact hres a (by simp)
    · exact ih (fun q hq => hres q (by simp [hq])) h

theorem shape_sf {l : List Pos} {g : Pos → BS} (hres : ∀ q ∈ l, SFb (g q)) {x : Pos × BS}
    (hx : x ∈ (l.zip (l.map g)).reverse) : SFb x.2 :=
  shape_sf' hres (List.mem_reverse.1 hx)

set_option hygiene false in
macro "rs_step3" : tactic => `(tactic| first
  | with_reducible refine pres_forIn_mem rs_refl rs_trans _ _ (fun _ _ _ => ?_)
  | exact rs_newBE _ _ _ _ _ _ (shape_sf hres ‹_›)
  | rs_step)

set_option maxHeartbeats 8000000 in
theorem mbRest_rs (n : Nat) (ih : EngS n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RS (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s hQ
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RS _) => g s hQ) (by repeat' rs_step) 
  · simp only [h]
    exact (fun (g : Pres RS _) => g s hQ) (by repeat' rs_step) 
  · simp only [h]
    rw [get_run_eq]
    have hres : ∀ q ∈ r.toPush, SFb (s.get q) := fun q _ => hQ.1 q
    refine (fun (g : Pres RS _) => g s hQ) ?_
    repeat' rs_step3

end UM.Speed

/-! ## (from InvPresMv2C) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engS_succ_0 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3 a4, SFb a2 → Pres RS (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hsf
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_1 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3, SFb a2 → Pres RS (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 hsf
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_2 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3, Pres RS (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_3 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2, Pres RS (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_4 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3, Pres RS (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_5 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3 a4, SFb a1 → Pres RS (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4 hsf
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_6 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2, Pres RS (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_7 (n : Nat) (ih : EngS n) : (∀ a0 a1, Pres RS (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_8 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3, Pres RS (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_9 (n : Nat) (ih : EngS n) : (∀ a0, Pres RS (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

end UM.Speed

/-! ## (from InvPresMv2D1) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engS_succ_10 (n : Nat) (ih : EngS n) : (Pres RS (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_11 (n : Nat) (ih : EngS n) : (Pres RS (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_12 (n : Nat) (ih : EngS n) : (∀ a0, Pres RS (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_13 (n : Nat) (ih : EngS n) : (∀ a0 a1, Pres RS (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

set_option maxHeartbeats 8000000 in
theorem engS_succ_14 (n : Nat) (ih : EngS n) : (∀ a0 a1, Pres RS (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

end UM.Speed

/-! ## (from InvPresMv2D2) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engS_succ_15 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3, Pres RS (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

end UM.Speed

/-! ## (from InvPresMv2D3) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engS_succ_16 (n : Nat) (ih : EngS n) : (∀ a0 a1 a2 a3, Pres RS (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rs_trans _ _ _ ?_ (mbRest_rs n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RS t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rs_refl t | exact h0 _ _ _ _ _ (show SFb BS.air from ⟨by decide, by decide⟩) t
  · exact rs_refl t

end UM.Speed

/-! ## (from InvPresMv2D4) -/
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engS_succ_19 (n : Nat) (ih : EngS n) : (∀ a0 a1, Pres RS (blockTick (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [blockTick.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rs_step

end UM.Speed

/-! ## (from InvPresMv2D4a) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rs_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RS (A s f)) (hB : Pres RS B) :
    Pres RS (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engS_succ_17 (n : Nat) (ih : EngS n) : (∀ a0, Pres RS (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bindV (V := fun be : BE => SFb be.moved) (rs_beOf _) (fun s hq => sf_beOf hq _) (fun be hbe => ?_)
  refine pres_ite ?_ (pres_pure rs_refl _)
  refine pres_bind rs_trans (rs_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rs_trans (rs_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rs_trans (rs_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rs_trans (rs_getS _) (fun x => ?_)
  refine rs_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rs_refl _)
  show Pres RS (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · refine pres_bindV (V := SFb) (pres_pure rs_refl _) (fun s hq => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun ns hns => ?_)
    exact pres_bind rs_trans (pres_discard (h0 _ _ _ _ _ hns)) (fun _ => h9 _)
  · refine pres_bindV (V := SFb) (rs_updateFromNeighbourShapes _ _) (fun s hq => sf_ufns _ _ hbe s) (fun ns hns => ?_)
    exact pres_bind rs_trans (pres_discard (h0 _ _ _ _ _ hns)) (fun _ => h9 _)

end UM.Speed

/-! ## (from InvPresMv2D4b) -/
namespace UM.Speed
open UM UM.Speed.X

theorem rs_match_mv {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RS (A s f)) (hB : Pres RS B) :
    Pres RS (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engS_succ_18 (n : Nat) (ih : EngS n) : (∀ a0, Pres RS (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  refine pres_bind rs_trans (pres_get rs_refl) (fun s0 => ?_)
  refine pres_bind rs_trans (rs_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bindV (V := fun be : BE => SFb be.moved) (rs_beOf _) (fun s hq => sf_beOf hq _) (fun be hbe => ?_)
  refine pres_ite ?_ (rs_beSet _ _ (fun _ => rfl))
  refine pres_bind rs_trans (rs_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rs_trans (rs_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rs_trans (rs_getS _) (fun x => ?_)
  refine rs_match_mv x _ _ (fun _ _ => ?_) (pres_pure rs_refl _)
  refine pres_bindV (V := SFb) (rs_updateFromNeighbourShapes _ _) (fun s hq => sf_ufns _ _ hbe s) (fun ns hns => ?_)
  refine pres_ite ?_ ?_
  · exact pres_bind rs_trans (pres_discard (h0 _ _ _ _ _ hbe)) (fun _ => h5 _ _ _ _ _ hns)
  · exact pres_bind rs_trans (pres_discard (h0 _ _ _ _ _ hns)) (fun _ => h9 _)

end UM.Speed

/-! ## (from InvPresMv2D) -/
namespace UM.Speed
open UM UM.Speed.X


theorem engS_succ (n : Nat) (ih : EngS n) : EngS (n+1) :=
  ⟨engS_succ_0 n ih, engS_succ_1 n ih, engS_succ_2 n ih, engS_succ_3 n ih, engS_succ_4 n ih, engS_succ_5 n ih, engS_succ_6 n ih, engS_succ_7 n ih, engS_succ_8 n ih, engS_succ_9 n ih, engS_succ_10 n ih, engS_succ_11 n ih, engS_succ_12 n ih, engS_succ_13 n ih, engS_succ_14 n ih, engS_succ_15 n ih, engS_succ_16 n ih, engS_succ_17 n ih, engS_succ_18 n ih, engS_succ_19 n ih⟩

theorem engS (n : Nat) : EngS n := by
  induction n with
  | zero => exact engS_zero
  | succ n ih => exact engS_succ n ih

end UM.Speed

/-! ## (from InvPresMv2E) -/
namespace UM.Speed
open UM

theorem rs_boundTick (n id : Nat) : Pres RS (boundTick n id) := by
  have hb : ∀ a0, Pres RS (beTick n a0) := fun a0 => (engS n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | rs_mv)

theorem rs_tbody (n w kept) : Pres RS (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rs_boundTick n _ | rs_mv)

theorem ph1_rs (n : Nat) : Pres RS (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RS (blockTick n a0 a1) := fun a0 a1 =>
    (engS n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | rs_mv)

theorem ph2_rs (n : Nat) : Pres RS (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rs_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RS (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engS k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | rs_mv)

theorem ph3_rs (n : Nat) : Pres RS (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rs_refl rs_trans l ([] : List Nat) (f := tbody n) (fun w k => rs_tbody n w k)
  repeat' (first | with_reducible exact this _ | rs_mv)


/-- every block entity of the heap (dead ones included) carries a slime/honey-free block. -/
def SFBE (s : St) : Prop := ∀ id, id < s.bes.size → SFb ((s.bes[id]! : BE).moved)



theorem slime_ph1 (n : Nat) (s : St) (h : QS s) : QS (ph1 n s) := ph1_rs n s h
theorem slime_ph2 (n : Nat) (s : St) (h : QS s) : QS (ph2 n s) := ph2_rs n s h
theorem slime_ph3 (n : Nat) (s : St) (h : QS s) : QS (ph3 n s) := ph3_rs n s h
theorem slime_triggerEvent (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) (h : QS s) :
    QS ((triggerEvent k st p b0 b1).run s).2 :=
  (engS k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s h

/-- the per-event statement `SlimeEv` of P2R, given that dead block entities are slime-free (the world part is
    `SlimeFreeS` itself on non-moving cells; a moving cell's block is read from its live BE). -/
theorem slimeEvQ (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) (h : QS s) :
    SlimeFreeS ((triggerEvent k st p b0 b1).run s).2 := qs_view (slime_triggerEvent k st p b0 b1 s h)

theorem world_sf {s : St} (h : SlimeFreeS s) (p : Pos) : SFb (s.world p) := by
  have := h p
  unfold View.blk at this
  have e : s.view.world p = s.world p := rfl
  rw [e] at this
  cases hw : s.world p <;> simp_all [SFb]

theorem qs_of_view {s : St} (h : SlimeFreeS s) (hb : SFBE s) : QS s := ⟨world_sf h, hb⟩

/-- `SlimeEv` of P2R, given the (unprovable from `SlimeFreeS` alone) fact that dead block entities are slime-free. -/
theorem slimeEv_of (hd : ∀ s : St, Inv3' s → SlimeFreeS s → SFBE s) :
    ∀ k st p b0 b1 (s : St), s.world p = st → Inv3' s → SlimeFreeS s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none → SlimeFreeS (triggerEvent k st p b0 b1 |>.run s).2 :=
  fun k st p b0 b1 s _ hI hs _ _ _ => slimeEvQ k st p b0 b1 s (qs_of_view hs (hd s hI hs))

end UM.Speed

#print axioms UM.Speed.slime_triggerEvent
#print axioms UM.Speed.slime_ph2
