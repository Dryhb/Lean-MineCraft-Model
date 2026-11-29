import UM.Speed.P2Acq
import UM.Speed.Quiet

/-! ## (from P2Loop) -/
/-
  UM.Speed.P2Loop : the block-event loop.  From a per-event accounting statement (hEv) and invariant
  preservation (hInv) derive `P2Spec`.
-/

namespace UM.Speed
open UM

/-- accounting for one block event (what the operational analysis has to deliver). -/
def EvFactI (I : St → Prop) : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → I s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none →
    zeroTicks (triggerEvent k st p b0 b1 |>.run s).2 = zeroTicks s →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (triggerEvent k st p b0 b1 |>.run s).2

/-- one block event preserves the invariant. -/
def EvInvI (I : St → Prop) : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → I s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none → I (triggerEvent k st p b0 b1 |>.run s).2

theorem zeroTicks_mono {a b : St} (h : Ext a b) : zeroTicks a ≤ zeroTicks b := by
  obtain ⟨new, e⟩ := h
  unfold zeroTicks; rw [e, List.filter_append, List.length_append]; omega

theorem frame_ev (k st p b0 b1) (s : St) : Frame s (triggerEvent k st p b0 b1 |>.run s).2 :=
  (engP frameTickOK.toPrimOK k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

theorem hand_ev (k st p b0 b1) (s : St) : (triggerEvent k st p b0 b1 |>.run s).2.handling = s.handling :=
  (engP hrTickOK.toPrimOK k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s

theorem rbe_nil (k : Nat) (s : St) (h : s.events = []) : (runBlockEvents (k+1)).run s = ((), s) := by
  rw [runBlockEvents.eq_2, getA']
  simp only [h]
  rfl

theorem rbe_cons (k : Nat) (s : St) (e : BEvent) (rest : List BEvent) (h : s.events = e :: rest) :
    (runBlockEvents (k+1)).run s = (runBlockEvents k).run
      (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) := by
  rw [runBlockEvents.eq_2]
  simp [StateT.run_bind, StateT.run_get, StateT.run_modify, h, getS, discard, Functor.mapConst]
  by_cases hc : (s.get e.pos).btype = e.type
  · have hc' : (s.world e.pos).btype = e.type := hc
    simp [hc', St.get, StateT.run_bind, StateT.map, Function.const]
    rfl
  · have hc' : ¬ (s.world e.pos).btype = e.type := hc
    simp [hc', St.get, StateT.run_bind]

abbrev EvFact : Prop := EvFactI Inv
theorem p2Spec_ofI (I : St → Prop) (hevI : ∀ (s : St) (rest : List BEvent), I s → I { s with events := rest })
    (hE : EvFactI I) (hI : EvInvI I) :
    ∀ n (s : St), I s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
      ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (ph2 n s) := by
  intro n
  induction n with
  | zero =>
    intro s _ _ hoos h2 _
    exfalso
    have : ph2 0 s = (setOos "fuel" |>.run s).2 := by
      show ((runBlockEvents 0).run s).2 = _
      rw [runBlockEvents.eq_1]
    rw [this] at h2
    unfold setOos at h2
    change (if s.oos.isNone = true then ({ s with oos := some "fuel" } : St) else s).oos = none at h2
    rw [hoos] at h2
    simp at h2
  | succ k ih =>
    intro s hinv hh hoos hoos2 hnz
    cases hev : s.events with
    | nil =>
      have : ph2 (k+1) s = s := by
        show ((runBlockEvents (k+1)).run s).2 = s
        rw [rbe_nil k s hev]
      rw [this]
      exact ⟨0, 0, by omega, (Acq_iff 0 0 s s).2 (Acq.refl s)⟩
    | cons e rest =>
      have hrun : ph2 (k+1) s = ph2 k (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) := by
        show ((runBlockEvents (k+1)).run s).2 = ((runBlockEvents k).run _).2
        rw [rbe_cons k s e rest hev]
      generalize hs2 : (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) = s2 at hrun
      rw [hrun] at hoos2 hnz ⊢
      have hF1 : Frame s { s with events := rest } := frame_of_q ⟨rfl, rfl, rfl, rfl⟩
      have hFin := frameSpec.2.1 k s2
      have hzm := zeroTicks_mono hFin.1
      have hoos2' : s2.oos = none := by
        cases h' : s2.oos with
        | none => rfl
        | some x => exfalso; have := hFin.2.2 (by rw [h']; rfl); rw [hoos2] at this; simp at this
      have hnz' : zeroTicks (ph2 k s2) = zeroTicks s := hnz
      have hz1 : zeroTicks { s with events := rest } = zeroTicks s := rfl
      have main : I s2 ∧ s2.handling = true ∧ Frame s s2 ∧ zeroTicks s2 = zeroTicks s ∧
          ∃ S P, S ≤ 12 * P ∧ Acq S (3 * (S + P)) s s2 := by
        by_cases hc : (s.get e.pos).btype = e.type
        · rw [if_pos hc] at hs2
          have hF2 := frame_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
          rw [hs2] at hF2
          have hzm2 := zeroTicks_mono hF2.1
          have hnz2 : zeroTicks s2 = zeroTicks { s with events := rest } := by omega
          have hev1 := hE k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl (hevI s rest hinv) hh hoos
            (by rw [hs2]; exact hoos2') (by rw [hs2]; exact hnz2)
          rw [hs2] at hev1
          obtain ⟨S, P, hSP, hAc⟩ := hev1
          refine ⟨?_, ?_, frame_trans hF1 hF2, by omega, S, P, hSP, ?_⟩
          · have := hI k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl (hevI s rest hinv) hh hoos
              (by rw [hs2]; exact hoos2')
            rw [hs2] at this; exact this
          · have := hand_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
            rw [hs2] at this; rw [this]; exact hh
          · have hA1 : Acq 0 0 s { s with events := rest } :=
              Qs.acq0 (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl)
            have := Acq.comp hA1 ((Acq_iff S P _ _).1 hAc) hF1 hF2
            simpa using this
        · rw [if_neg hc] at hs2
          subst hs2
          refine ⟨hevI s rest hinv, hh, hF1, hz1, 0, 0, by omega, ?_⟩
          simpa using (Qs.acq0 (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl))
      obtain ⟨hi2, hh2, hF12, hz2, S1, P1, hS1, hA1⟩ := main
      obtain ⟨S2, P2, hS2, hA2⟩ := ih s2 hi2 hh2 hoos2' hoos2 (by unfold NZ; omega)
      refine ⟨S1 + S2, P1 + P2, by omega, (Acq_iff _ _ _ _).2 ?_⟩
      have := Acq.comp hA1 ((Acq_iff S2 P2 _ _).1 hA2) hF12 hFin
      have e3 : 3 * (S1 + P1) + 3 * (S2 + P2) = 3 * (S1 + S2 + (P1 + P2)) := by omega
      rw [e3] at this
      exact this

end UM.Speed

/-! ## (from P2Op) -/
/-
  UM.Speed.P2Op : operational lemmas about the engine's primitive writes (setBlock etc.) in the
  situations of phase 2.  Cascades are quiet (Quiet.lean, `SQ`).
-/

namespace UM.Speed
open UM

/-- the state with cell `p` overwritten (log untouched). -/
def wr (t : St) (p : Pos) (st : BS) : St := { t with world := updFun t.world p st }

/-- the tail of `chunkSet` after the write -/
def chunkRest (n : Nat) (site : Site) (p : Pos) (st : BS) (flags : Nat) (old : BS) : M (Option BS) := do
  let changed := old.btype != st.btype
  let moved := bit flags 64
  if changed && old.hasBE then
    if !bit flags 256 then
      match ← getBE p with
      | some id => beFinalTick n id
      | none => pure ()
    removeBlockEntity p
  if changed && (bit flags 1 || moved) then affectRemoval n old p moved
  if (← getS p).btype != st.btype then return none
  if !bit flags 512 then onPlace n st p old moved
  if st.hasBE && (← getS p).btype == st.btype then
    match ← getBE p with
    | none => pure ()
    | some id => do beSet id fun b => { b with cached := st }; updateTicker id
  return some old

theorem chunkSet_eqD (n : Nat) (site : Site) (p : Pos) (st : BS) (flags : Nat) :
    chunkSet (n+1) site p st flags =
      (do let old ← getS p
          if old == st then return none
          writeCell site p old st
          chunkRest n site p st flags old) := by
  rw [chunkSet.eq_2]
  rfl

theorem getBE_none (p : Pos) (t : St) (h : t.beAt p = none) : ((getBE p).run t).1 = none := by
  unfold St.beAt at h
  unfold getBE
  rw [getA']
  cases hm : t.beMap p with
  | none => simp [hm]; rfl
  | some id =>
    rw [hm] at h
    by_cases hr : t.bes[id]!.removed = true
    · simp [hm, hr, StateT.run_bind, StateT.run_modify]; rfl
    · simp [hr] at h

/-- the last part of the tail -/
def chunkTail2 (p : Pos) (st : BS) (old : BS) : M (Option BS) := do
  let z ← getS p
  if st.hasBE && z.btype == st.btype then
    match ← getBE p with
    | none => pure ()
    | some id => do beSet id fun b => { b with cached := st }; updateTicker id
  return some old

/-- the tail of `chunkRest` -/
def chunkTailD (n : Nat) (p : Pos) (st : BS) (fl : Nat) (old : BS) : M (Option BS) := do
  let y ← getS p
  if y.btype != st.btype then return none
  if !bit fl 512 then onPlace n st p old (bit fl 64)
  chunkTail2 p st old

theorem chunkRest_eq (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (old : BS) (hb : old.hasBE = false) :
    chunkRest n site p st fl old =
      (do if (old.btype != st.btype && (bit fl 1 || bit fl 64)) = true then affectRemoval n old p (bit fl 64)
          chunkTailD n p st fl old) := by
  unfold chunkRest chunkTailD chunkTail2
  simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem chunkTail2_sq (p : Pos) (st : BS) (old : BS) :
    Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTail2 p st old) := by
  unfold chunkTail2
  refine Sq_getS p fun z => ?_
  refine Sq_ite ?_ ?_
  · refine Sq_bind_K (fun x _ _ => x = none) (fun s hs => ⟨Sq_getBE p s trivial, ?_⟩) fun x => ?_
    · apply getBE_none; apply hs.1.1; exact (Bool.and_eq_true_iff.1 hs.2).1
    · intro s1 ⟨s, hs, hq, hx⟩
      subst hx
      exact Qs.refl s1
  · exact Sq_pure _ _

theorem chunkTailD_sq (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (fl : Nat) (old : BS) :
    Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTailD n p st fl old) := by
  unfold chunkTailD
  refine Sq_getS p fun y => ?_
  refine Sq_ite (Sq_pure _ _) ?_
  have hbt : Sq (fun s => (st.hasBE = true → s.beAt p = none) ∧ s.world p = y ∧ ¬ (y.btype != st.btype) = true)
      (if (!bit fl 512) = true then do
        onPlace n st p old (bit fl 64)
        chunkTail2 p st old
      else chunkTail2 p st old) := by
    refine Sq_ite ?_ ?_
    · refine Sq_bind (Sq.mono ?_ (ih.onPlace st p old (bit fl 64))) fun _ => ?_
      · rintro s ⟨⟨_, h2, h3⟩, _⟩
        rw [h2]; simpa using h3
      · refine Sq.mono ?_ (chunkTail2_sq p st old)
        rintro s1 ⟨s, ⟨⟨h1, _⟩, _⟩, hq⟩ hy
        rw [hq.2.1 p]; exact h1 hy
    · refine Sq.mono ?_ (chunkTail2_sq p st old)
      intro s hs; exact hs.1.1
  refine Sq.mono ?_ hbt
  intro s hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

theorem chunkSet_spec (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    Qs (wr t p st) ((chunkSet (n+1) site p st fl).run t).2 := by
  have ih := SQ.all n
  rw [chunkSet_eqD]
  have e0 : ∀ (f : BS → M (Option BS)), ((getS p >>= f).run t) = (f (t.world p)).run t := fun f => rfl
  rw [e0]
  by_cases h : (t.world p == st) = true
  · have h' : t.world p = st := by simpa using h
    rw [if_pos h]
    refine Qs.of_same rfl rfl ?_
    show t.world = updFun t.world p st
    funext q; by_cases hq : q = p
    · subst hq; simp [updFun, h']
    · simp [updFun, hq]
  · rw [if_neg h]
    show Qs (wr t p st) ((chunkRest n site p st fl (t.world p)
      ).run { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }).2
    rw [chunkRest_eq n site p st fl _ hb]
    have hT : Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTailD n p st fl (t.world p)) :=
      chunkTailD_sq n ih p st fl _
    have hs : Sq (fun s => st.hasBE = true → s.beAt p = none)
        (if (((t.world p).btype != st.btype) && (bit fl 1 || bit fl 64)) = true then
            (affectRemoval n (t.world p) p (bit fl 64) >>= fun _ => chunkTailD n p st fl (t.world p))
          else chunkTailD n p st fl (t.world p)) :=
      Sq_ite (Sq_bind (Sq_true (ih.affectRemoval _ _ _))
        (fun _ => Sq.mono (fun s1 ⟨s, hs, hq⟩ hy => by rw [hq.2.1 p]; exact hs.1 hy) hT))
        (Sq.mono (fun s hs => hs.1) hT)
    have := hs { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log } (fun hy => hbe hy)
    exact (Qs.of_same (a := wr t p st) (b := { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }) rfl rfl rfl).trans this

theorem outOfFuel_oos {α} [Inhabited α] (s : St) : ((outOfFuel : M α).run s).2.oos.isSome = true := by
  unfold outOfFuel setOos
  show (if s.oos.isNone = true then ({ s with oos := some "fuel" } : St) else s).oos.isSome = true
  by_cases h : s.oos.isNone = true
  · simp [h]
  · simp only [h]; cases hh : s.oos <;> simp_all

def setBlockRest (n : Nat) (p : Pos) (st : BS) (flags : Nat) (limit : Int) (r : Option BS) : M Bool :=
  match r with
  | none => return false
  | some old => do
    if (← getS p) == st then
      if bit flags 1 then updateNeighborsAt n p old.btype
      if !bit flags 16 && limit > 0 then
        updateNeighbourShapes n st p (clr flags 33) (limit - 1)
    return true

theorem setBlock_eq (n : Nat) (site : Site) (p : Pos) (st : BS) (flags : Nat) (limit : Int) :
    setBlock (n+1) site p st flags limit =
      (chunkSet n site p st flags >>= fun r => setBlockRest n p st flags limit r) := by
  rw [setBlock.eq_2]
  rfl

theorem setBlockRest_sq (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (flags : Nat) (limit : Int) (r : Option BS) :
    Sq (fun _ => True) (setBlockRest n p st flags limit r) := by
  unfold setBlockRest
  split
  · exact Sq_pure _ _
  · rename_i old
    refine Sq_true (Sq0_bind (Sq0_getS p) fun y => ?_)
    sq0

theorem setBlock_spec (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    ((setBlock (n+1) site p st fl lim).run t).2.oos.isSome = true ∨
      Qs (wr t p st) ((setBlock (n+1) site p st fl lim).run t).2 := by
  rw [setBlock_eq]
  cases n with
  | zero =>
    left
    rw [chunkSet.eq_1]
    show ((setBlockRest 0 p st fl lim none).run ((outOfFuel : M (Option BS)).run t).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) t
  | succ m =>
    right
    have h1 := chunkSet_spec m site p st fl t hb hbe
    have h2 := setBlockRest_sq (m+1) (SQ.all _) p st fl lim ((chunkSet (m+1) site p st fl).run t).1
      ((chunkSet (m+1) site p st fl).run t).2 trivial
    exact h1.trans h2

/-- the piston arm of `triggerEvent` (copied verbatim). -/
def pistonEv (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) : M Bool := do
  let extendedState := BS.piston sticky dir true
  let sig := (← get).pistonSignal p dir
  if sig && (b0 == 1 || b0 == 2) then
    discard <| setBlock n .pistonRecheck p extendedState 2 512
    return false
  if !sig && b0 == 0 then return false
  if b0 == 0 then
    if !(← moveBlocks n p dir sticky true) then return false
    discard <| setBlock n .pistonExtended p extendedState 67 512
    return true
  else if b0 == 1 || b0 == 2 then
    match ← getBE (p.rel dir) with
    | some id => beFinalTick n id
    | none => pure ()
    let mp := BS.moving sticky dir
    discard <| setBlock n .pistonToMoving p mp 276 512
    let id ← newBE p mp (.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true
    setBlockEntity id
    updateNeighborsAt n p .moving
    updateNeighbourShapes n mp p 2 512
    if sticky then
      let two := p.rel dir 2
      let ms ← getS two
      let mut piece := false
      match ms with
      | .moving .. =>
        match ← getBE two with
        | some j =>
          let e ← beOf j
          if e.dir == dir && e.extending then
            beFinalTick n j
            piece := true
        | none => pure ()
      | _ => pure ()
      if !piece then
        let s ← get
        if b0 != 1 || ms.isAir || !s.isPushable ms two dir.opp false dir
           || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston) then
          discard <| setBlock n .removeBlock (p.rel dir) .air 3 512
        else discard <| moveBlocks n p dir sticky false
    else
      discard <| setBlock n .removeBlock (p.rel dir) .air 3 512
    return true
  else return true

theorem triggerEvent_piston (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b0 b1 : Nat) :
    triggerEvent (n+1) (.piston sticky dir e) p b0 b1 = pistonEv n sticky dir p b0 b1 := by
  rw [triggerEvent.eq_2]
  rfl

end UM.Speed

/-! ## (from P2Ev) -/
/-
  UM.Speed.P2Ev : accounting of one block event (`EvFact`), branch by branch.
-/

namespace UM.Speed
open UM

theorem acct_of_qs {a b : St} (h : Qs a b) (hf : Frame a b) : Acct 0 0 0 a b := by
  have := Qs.acq0 h
  exact (Acq_iff 0 0 a b).2 (by simpa using this)

theorem acct_refl (a : St) : Acct 0 0 0 a a := (Acq_iff 0 0 a a).2 (by simpa using Acq.refl a)

theorem run_pistonEv_recheck (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) (t : St)
    (hs : t.pistonSignal p dir = true) (hb : b0 = 1 ∨ b0 = 2) :
    (pistonEv n sticky dir p b0 b1).run t =
      ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run t) := by
  unfold pistonEv
  rw [getA']
  have : (b0 == 1 || b0 == 2) = true := by rcases hb with h | h <;> simp [h]
  simp [hs, this, discard]
  rfl

theorem hcr_of_wr {t t' : St} {p : Pos} {st : BS} (h : Qs (wr t p st) t') :
    ∀ q, q ≠ p → CR (t.view.world q) (t'.view.world q) ∧ t.view.be q = t'.view.be q := by
  intro q hq
  refine ⟨?_, ?_⟩
  · have := h.2.2 q
    simpa [wr, updFun, hq, St.view] using this
  · have := h.2.1 q
    simp only [St.view]
    rw [this]; rfl

/-- a single edited cell, quiet elsewhere. -/
theorem acq_edit {t t' : St} {p : Pos} {st : BS} (G : Nat) (h : Qs (wr t p st) t') (hF : Frame t t')
    (hp0 : NC t.view p)
    (hp : t'.view.real p = true → t.view.real p = true ∧ t.view.w p + G ≤ t'.view.w p)
    (hG : 0 < G → t'.view.real p = true) : Acq 0 G t t' :=
  Acq_of_AV hF (AV_edit t.view t'.view p G (hcr_of_wr h) hp0 hp hG)

theorem run_pistonEv_nosig (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) (t : St)
    (hs : t.pistonSignal p dir = false) :
    (pistonEv n sticky dir p 0 b1).run t = (false, t) := by
  unfold pistonEv
  rw [getA']
  simp [hs]
  rfl

theorem run_pistonEv_other (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) (t : St)
    (h0 : b0 ≠ 0) (h1 : b0 ≠ 1) (h2 : b0 ≠ 2) :
    (pistonEv n sticky dir p b0 b1).run t = (true, t) := by
  unfold pistonEv
  rw [getA']
  simp [h0, h1, h2]
  rfl

theorem triggerEvent_zero (st : BS) (p : Pos) (b0 b1 : Nat) :
    triggerEvent 0 st p b0 b1 = outOfFuel := by
  rw [triggerEvent.eq_1]

theorem pw_real_piston (s : Bool) (f : Dir) (e : Bool) (V : View) (p : Pos) (h : V.world p = .piston s f e) :
    V.real p = true := by
  rw [real_of_nonmoving V p (by intro s' f' h'; rw [h] at h'; cases h')]; rw [h]; rfl

theorem ev_recheck (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (s : St)
    (hst : s.world p = BS.piston sticky dir e)
    (hres : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2.oos = none)
    (hfr : Frame s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2) :
    Acct 0 0 0 s ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 := by
  have hdef : ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512 >>= fun _ => pure false : M Bool).run s).2 =
      ((setBlock n .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 := rfl
  rw [hdef] at hres hfr ⊢
  cases n with
  | zero =>
    exfalso
    rw [setBlock.eq_1] at hres
    have h2 := outOfFuel_oos (α := Bool) s
    rw [hres] at h2; simp at h2
  | succ m =>
    have hb : (s.world p).hasBE = false := by rw [hst]; rfl
    rcases setBlock_spec m .pistonRecheck p (BS.piston sticky dir true) 2 512 s hb (fun h => by simp [BS.hasBE] at h) with h | h
    · exfalso; rw [hres] at h; simp at h
    · generalize ((setBlock (m+1) .pistonRecheck p (BS.piston sticky dir true) 2 512).run s).2 = t' at h hfr ⊢
      refine (Acq_iff 0 0 s _).2 ?_
      have hnc : NC s.view p := by
        intro s' f' h'; exact absurd h' (by simp [St.view, hst])
      have hreal : s.view.real p = true := pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst)
      have := acq_edit (t := s) (t' := t') (p := p) (st := BS.piston sticky dir true) 0 h hfr hnc
        (fun hr => ⟨hreal, ?_⟩) (fun h => absurd h (by omega))
      · simpa using this
      · cases e
        · have : s.view.w p = 0 := by
            apply w_zero_of
            · intro a b h'; simp [St.view, hst] at h'
            · intro a b h'; simp [St.view, hst] at h'
          omega
        · have hCRp : CR (s.view.world p) (t'.view.world p) := by
            have := h.2.2 p
            simpa [wr, updFun, hst, St.view] using this
          have hbep : s.view.be p = t'.view.be p := by
            have := h.2.1 p
            simp only [St.view]; rw [this]; rfl
          have hz : ∀ z, (CR (s.view.world z) (t'.view.world z) ∧ s.view.be z = t'.view.be z) ∨ NC s.view z := by
            intro z
            by_cases hzp : z = p
            · subst hzp; exact Or.inl ⟨hCRp, hbep⟩
            · exact Or.inl (hcr_of_wr h z hzp)
          have := (cr_cell2 p hCRp hbep hz).2 hr
          omega

/-- remaining branch 1: the extension event `b0 = 0` with the piston signal on. -/
def ExtFact : Prop :=
  ∀ n sticky dir e p b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = true →
    (pistonEv n sticky dir p 0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p 0 b1 |>.run s).2 = zeroTicks s →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (pistonEv n sticky dir p 0 b1 |>.run s).2

/-- remaining branch 2: the retraction event `b0 ∈ {1,2}` with the piston signal off. -/
def RetFact : Prop :=
  ∀ n sticky dir e p b0 b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → s.handling = true →
    s.oos = none → s.pistonSignal p dir = false → (b0 = 1 ∨ b0 = 2) →
    (pistonEv n sticky dir p b0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p b0 b1 |>.run s).2 = zeroTicks s →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (pistonEv n sticky dir p b0 b1 |>.run s).2

theorem evFact_of (hE : ExtFact) (hR : RetFact) : EvFact := by
  intro k st p b0 b1 s hst hinv hh hoos hres hz
  cases k with
  | zero =>
    exfalso
    rw [triggerEvent_zero] at hres
    have := outOfFuel_oos (α := Bool) s
    rw [hres] at this; simp at this
  | succ n =>
    have hfr := frame_ev (n+1) st p b0 b1 s
    cases st with
    | noteBlock i kk pw =>
      rw [triggerEvent.eq_3]
      exact ⟨0, 0, by omega, acct_refl s⟩
    | moving sticky f =>
      rw [triggerEvent.eq_4]
      refine ⟨0, 0, by omega, ?_⟩
      have hq : Qs s ((discard (getBE p) >>= fun _ => pure false : M Bool).run s).2 :=
        Sq_getBE p s trivial
      rw [triggerEvent.eq_4] at hfr
      exact acct_of_qs hq hfr
    | piston sticky dir e =>
      rw [triggerEvent_piston] at hres hz hfr ⊢
      by_cases hsig : s.pistonSignal p dir = true
      · by_cases hb : b0 = 1 ∨ b0 = 2
        · -- recheck
          rw [run_pistonEv_recheck n sticky dir p b0 b1 s hsig hb] at hres hz hfr ⊢
          exact ⟨0, 0, by omega, ev_recheck n sticky dir e p s hst hres hfr⟩
        · by_cases h0 : b0 = 0
          · subst h0
            exact hE n sticky dir e p b1 s hst hinv hh hoos hsig hres hz
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact ⟨0, 0, by omega, acct_refl s⟩
      · have hsig' : s.pistonSignal p dir = false := by simpa using hsig
        by_cases hb : b0 = 1 ∨ b0 = 2
        · exact hR n sticky dir e p b0 b1 s hst hinv hh hoos hsig' hb hres hz
        · by_cases h0 : b0 = 0
          · subst h0
            rw [run_pistonEv_nosig n sticky dir p b1 s hsig']
            exact ⟨0, 0, by omega, acct_refl s⟩
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact ⟨0, 0, by omega, acct_refl s⟩
    | _ =>
      all_goals (
        rw [triggerEvent.eq_5 _ _ _ _ _ (by intro a b c h; cases h) (by intro a b c h; cases h) (by intro a b h; cases h)]
        exact ⟨0, 0, by omega, acct_refl s⟩)

end UM.Speed
