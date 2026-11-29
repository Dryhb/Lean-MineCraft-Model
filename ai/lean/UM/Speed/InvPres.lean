/-
  UM.Speed.InvPres : `invSpec'` (invariant preservation of the three phases) for the strengthened invariant
  `Inv'` (see the report: `Inv` alone is not inductive).
-/
import UM.Speed.Frame

namespace UM.Speed
open UM

/-! ## Array helpers -/

theorem bes_modify_get (a : Array BE) (i j : Nat) (f : BE → BE) :
    (a.modify i f)[j]! = if i = j ∧ i < a.size then f a[j]! else a[j]! := by
  by_cases h : j < a.size
  · by_cases hi : i = j
    · subst hi; simp [Array.modify, Array.modifyM, getElem!_pos, h]
    · simp [Array.modify, Array.modifyM, hi, getElem!_pos, h]
      split <;> simp [getElem!_pos, Array.getElem_set, hi, h]
  · have h2 : ¬ j < (a.modify i f).size := by simpa using h
    simp [getElem!_neg, h]
    intro h3; omega

theorem bes_push_get (a : Array BE) (b : BE) (j : Nat) (h : j < a.size) : (a.push b)[j]! = a[j]! := by
  simp [getElem!_pos, h, Array.getElem_push, Nat.lt_succ_of_lt h]

theorem bes_push_last (a : Array BE) (b : BE) : (a.push b)[a.size]! = b := by
  simp [getElem!_pos]

theorem wr_set_get (a : Array (Option Nat)) (i j : Nat) (v : Option Nat) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  by_cases h : j < a.size
  · by_cases hi : i = j
    · subst hi; simp [getElem!_pos, h]
    · simp [getElem!_pos, h, hi]
  · have h2 : ¬ j < (a.set! i v).size := by simpa using h
    simp [getElem!_neg, h]
    intro h3; omega

theorem wr_push_get_lt (a : Array (Option Nat)) (v : Option Nat) (j : Nat) (h : j < a.size) :
    (a.push v)[j]! = a[j]! := by
  simp [getElem!_pos, h, Array.getElem_push, Nat.lt_succ_of_lt h]

theorem wr_push_last (a : Array (Option Nat)) (v : Option Nat) : (a.push v)[a.size]! = v := by
  simp [getElem!_pos]

theorem wr_oob (a : Array (Option Nat)) (j : Nat) (h : ¬ j < a.size) : a[j]! = none := by
  simp [getElem!_neg, h]; rfl

/-! ## The structural invariant -/

structure Jw (W : Pos → BS) (s : St) : Prop where
  mapSize : ∀ p id, s.beMap p = some id → id < s.bes.size
  mapPos : ∀ p id, s.beMap p = some id → s.bes[id]!.pos = p
  mapMov : ∀ p id, s.beMap p = some id → s.bes[id]!.removed = false → (W p).isMoving = true
  prog : ∀ id, id < s.bes.size → s.bes[id]!.progress ≤ 2 ∧ s.bes[id]!.progressO ≤ s.bes[id]!.progress
  live : ∀ id, id < s.bes.size → s.bes[id]!.removed = false → s.bes[id]!.hasLevel = true →
    s.beMap s.bes[id]!.pos = some id
  cachedMov : ∀ id, id < s.bes.size → s.bes[id]!.cached.isMoving = true
  wrTA : ∀ w id, s.wr[w]! = some id → id < s.bes.size ∧ s.tickerAt s.bes[id]!.pos = some w
  tk : ∀ p id, s.beMap p = some id → s.bes[id]!.removed = false → s.tickerAt p ≠ none
  tNodup : s.tickers.Nodup
  tLt : ∀ w ∈ s.tickers, w < s.wr.size

/-- the structural invariant. -/
abbrev J (s : St) : Prop := Jw s.world s

/-- the fields J talks about. -/
def SameJ (s s' : St) : Prop :=
  s'.world = s.world ∧ s'.bes = s.bes ∧ s'.beMap = s.beMap ∧ s'.wr = s.wr ∧ s'.tickerAt = s.tickerAt ∧
  s'.tickers = s.tickers

theorem J_of_same {s s' : St} (h : SameJ s s') (hJ : J s) : J s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hJ
  exact ⟨by simpa only [h1, h2, h3, h4, h5, h6] using a1, by simpa only [h1, h2, h3, h4, h5, h6] using a2,
    by simpa only [h1, h2, h3, h4, h5, h6] using a3, by simpa only [h1, h2, h3, h4, h5, h6] using a4,
    by simpa only [h1, h2, h3, h4, h5, h6] using a5, by simpa only [h1, h2, h3, h4, h5, h6] using a6,
    by simpa only [h1, h2, h3, h4, h5, h6] using a7, by simpa only [h1, h2, h3, h4, h5, h6] using a8,
    by simpa only [h1, h2, h3, h4, h5, h6] using a9, by simpa only [h1, h2, h3, h4, h5, h6] using a10⟩

theorem Jw_of_same {W : Pos → BS} {s s' : St} (h : s'.bes = s.bes ∧ s'.beMap = s.beMap ∧ s'.wr = s.wr ∧
    s'.tickerAt = s.tickerAt ∧ s'.tickers = s.tickers) (hJ : Jw W s) : Jw W s' := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hJ
  exact ⟨by simpa only [h2, h3, h4, h5, h6] using a1, by simpa only [h2, h3, h4, h5, h6] using a2,
    by simpa only [h2, h3, h4, h5, h6] using a3, by simpa only [h2, h3, h4, h5, h6] using a4,
    by simpa only [h2, h3, h4, h5, h6] using a5, by simpa only [h2, h3, h4, h5, h6] using a6,
    by simpa only [h2, h3, h4, h5, h6] using a7, by simpa only [h2, h3, h4, h5, h6] using a8,
    by simpa only [h2, h3, h4, h5, h6] using a9, by simpa only [h2, h3, h4, h5, h6] using a10⟩

theorem sameJ_refl (s : St) : SameJ s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem modify_cases (a : Array BE) (i j : Nat) (f : BE → BE) :
    (a.modify i f)[j]! = a[j]! ∨ (i < a.size ∧ (a.modify i f)[j]! = f a[j]!) := by
  rw [bes_modify_get]
  split
  · rename_i h; right; exact ⟨h.2, by simp [bes_modify_get, h]⟩
  · left; rfl

theorem J_beSet {W : Pos → BS} {s : St} (hJ : Jw W s) (id : Nat) (f : BE → BE)
    (hpos : ∀ b, (f b).pos = b.pos)
    (hprog : ∀ b, b.progress ≤ 2 → b.progressO ≤ b.progress → (f b).progress ≤ 2 ∧ (f b).progressO ≤ (f b).progress)
    (hcached : ∀ b, b.cached.isMoving = true → (f b).cached.isMoving = true)
    (hrem : ∀ b, (f b).removed = true ∨ ((f b).removed = b.removed ∧ (f b).hasLevel = b.hasLevel)) :
    Jw W { s with bes := s.bes.modify id f } := by
  have hsz : (s.bes.modify id f).size = s.bes.size := Array.size_modify
  -- position is unchanged
  have hP : ∀ j : Nat, ((s.bes.modify id f)[j]! : BE).pos = (s.bes[j]! : BE).pos := by
    intro j; rcases modify_cases s.bes id j f with h | ⟨_, h⟩
    · rw [h]
    · rw [h, hpos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p id' h; simp only [hsz]; exact hJ.mapSize p id' h
  · intro p id' h; simp only at h; rw [hP]; exact hJ.mapPos p id' h
  · intro p id' h hr
    simp only at h hr ⊢
    rcases modify_cases s.bes id id' f with h2 | ⟨_, h2⟩
    · rw [h2] at hr; exact hJ.mapMov p id' h hr
    · rw [h2] at hr
      rcases hrem s.bes[id']! with h3 | ⟨h3, _⟩
      · rw [h3] at hr; exact absurd hr (by simp)
      · rw [h3] at hr; exact hJ.mapMov p id' h hr
  · intro id' hlt
    simp only [hsz] at hlt
    have := hJ.prog id' hlt
    rcases modify_cases s.bes id id' f with h2 | ⟨_, h2⟩
    · simp only [h2]; exact this
    · simp only [h2]; exact hprog _ this.1 this.2
  · intro id' hlt hr hl
    simp only [hsz] at hlt
    simp only at hr hl ⊢
    rw [hP]
    rcases modify_cases s.bes id id' f with h2 | ⟨_, h2⟩
    · rw [h2] at hr hl; exact hJ.live id' hlt hr hl
    · rw [h2] at hr hl
      rcases hrem s.bes[id']! with h3 | ⟨h3, h4⟩
      · rw [h3] at hr; exact absurd hr (by simp)
      · rw [h3] at hr; rw [h4] at hl; exact hJ.live id' hlt hr hl
  · intro id' hlt
    simp only [hsz] at hlt
    have := hJ.cachedMov id' hlt
    rcases modify_cases s.bes id id' f with h2 | ⟨_, h2⟩
    · simp only [h2]; exact this
    · simp only [h2]; exact hcached _ this
  · intro w id' h
    simp only at h ⊢
    rw [hP, hsz]; exact hJ.wrTA w id' h
  · intro p id' h hr
    simp only at h hr ⊢
    rcases modify_cases s.bes id id' f with h2 | ⟨_, h2⟩
    · rw [h2] at hr; exact hJ.tk p id' h hr
    · rw [h2] at hr
      rcases hrem s.bes[id']! with h3 | ⟨h3, _⟩
      · rw [h3] at hr; exact absurd hr (by simp)
      · rw [h3] at hr; exact hJ.tk p id' h hr
  · exact hJ.tNodup
  · exact hJ.tLt


def rmT (p : Pos) (s : St) : St :=
  match s.tickerAt p with
  | none => s
  | some w => { s with tickerAt := updFun s.tickerAt p none, wr := s.wr.set! w none }

theorem removeTicker_run (p : Pos) (s : St) : ((removeTicker p).run s).2 = rmT p s := rfl

theorem J_rmT {W : Pos → BS} {s : St} (hJ : Jw W s) (p : Pos) (h : ∀ id, s.beMap p = some id → s.bes[id]!.removed = true) :
    Jw W (rmT p s) := by
  unfold rmT
  split
  · exact hJ
  · rename_i w hw
    refine ⟨hJ.mapSize, hJ.mapPos, hJ.mapMov, hJ.prog, hJ.live, hJ.cachedMov, ?_, ?_, hJ.tNodup, ?_⟩
    · intro w' id' h'
      simp only [wr_set_get] at h'
      have h2 : ¬ (w = w' ∧ w < s.wr.size) := by
        intro hc
        rw [if_pos hc] at h'; exact absurd h' (by simp)
      rw [if_neg h2] at h'
      obtain ⟨hlt, hta⟩ := hJ.wrTA w' id' h'
      refine ⟨hlt, ?_⟩
      simp only [updFun]
      by_cases hq : s.bes[id']!.pos = p
      · exfalso; rw [hq, hw] at hta
        have hww : w = w' := by simpa using hta
        subst hww
        apply h2; refine ⟨rfl, ?_⟩
        refine Classical.byContradiction fun hn => ?_
        rw [wr_oob _ _ hn] at h'; exact absurd h' (by simp)
      · rw [if_neg hq]; exact hta
    · intro p' id' h1 h2
      simp only [updFun]
      by_cases hq : p' = p
      · subst hq; rw [h id' h1] at h2; exact absurd h2 (by simp)
      · rw [if_neg hq]; exact hJ.tk p' id' h1 h2
    · intro w' hw'; simpa using hJ.tLt w' hw'


theorem rmT_world (p : Pos) (s : St) : (rmT p s).world = s.world := by
  unfold rmT; split <;> rfl

theorem J_rmT_J {s : St} (hJ : J s) (p : Pos) (h : ∀ id, s.beMap p = some id → s.bes[id]!.removed = true) :
    J (rmT p s) := by
  have := J_rmT hJ p h
  unfold J; rw [rmT_world]; exact this

/-- the relation of the structural induction. -/
def R1 (s s' : St) : Prop :=
  J s → s'.tickingBE = s.tickingBE ∧ s.wr.size ≤ s'.wr.size ∧ J s' ∧ s'.pendingT = s.pendingT

theorem r1_refl (s : St) : R1 s s := fun h => ⟨rfl, Nat.le_refl _, h, rfl⟩
theorem r1_trans (a b c : St) : R1 a b → R1 b c → R1 a c := by
  intro h1 h2 hj
  obtain ⟨a1, a2, a3, a4⟩ := h1 hj
  obtain ⟨b1, b2, b3, b4⟩ := h2 a3
  exact ⟨b1.trans a1, Nat.le_trans a2 b2, b3, b4.trans a4⟩

theorem r1_ofJ {s s' : St} (ht : s'.tickingBE = s.tickingBE) (hw : s.wr.size ≤ s'.wr.size)
    (hp : s'.pendingT = s.pendingT) (hj : J s → J s') : R1 s s' := fun h => ⟨ht, hw, hj h, hp⟩

theorem J_clearMap {W : Pos → BS} {s : St} (hJ : Jw W s) (p : Pos) (h : ∀ id, s.beMap p = some id → s.bes[id]!.removed = true) :
    Jw W { s with beMap := updFun s.beMap p none } := by
  refine ⟨?_, ?_, ?_, hJ.prog, ?_, hJ.cachedMov, hJ.wrTA, ?_, hJ.tNodup, hJ.tLt⟩
  · intro q id' h1; simp only [updFun] at h1
    by_cases hq : q = p
    · rw [if_pos hq] at h1; cases h1
    · rw [if_neg hq] at h1; exact hJ.mapSize q id' h1
  · intro q id' h1; simp only [updFun] at h1
    by_cases hq : q = p
    · rw [if_pos hq] at h1; cases h1
    · rw [if_neg hq] at h1; exact hJ.mapPos q id' h1
  · intro q id' h1 h2; simp only [updFun] at h1
    by_cases hq : q = p
    · rw [if_pos hq] at h1; cases h1
    · rw [if_neg hq] at h1; exact hJ.mapMov q id' h1 h2
  · intro id' hlt hr hl
    have := hJ.live id' hlt hr hl
    simp only [updFun]
    by_cases hq : s.bes[id']!.pos = p
    · exfalso; rw [hq] at this; rw [h id' this] at hr; exact absurd hr (by simp)
    · rw [if_neg hq]; exact this
  · intro q id' h1 h2; simp only [updFun] at h1
    by_cases hq : q = p
    · rw [if_pos hq] at h1; cases h1
    · rw [if_neg hq] at h1; exact hJ.tk q id' h1 h2

set_option hygiene false in
macro "msimp" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [$l,*, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, beSet])

theorem R1_getBE (p : Pos) : Pres R1 (getBE p) := by
  intro s
  cases hm : s.beMap p
  · have : ((getBE p).run s).2 = s := by msimp [getBE, hm]
    rw [this]; exact r1_refl s
  · rename_i id
    by_cases hr : s.bes[id]!.removed = true
    · have : ((getBE p).run s).2 = { s with beMap := updFun s.beMap p none } := by msimp [getBE, hm, hr]
      rw [this]
      refine r1_ofJ rfl (Nat.le_refl _) rfl (fun hJ => J_clearMap hJ p ?_)
      intro id' h; rw [hm] at h; cases h; exact hr
    · have : ((getBE p).run s).2 = s := by msimp [getBE, hm, hr]
      rw [this]; exact r1_refl s

theorem removeBlockEntity_run_some (p : Pos) (s : St) (id : Nat) (hm : s.beMap p = some id) :
    ((removeBlockEntity p).run s).2 =
      rmT p { s with beMap := updFun s.beMap p none, bes := s.bes.modify id fun b => { b with removed := true } } := by
  msimp [removeBlockEntity, hm]; rfl

theorem removeBlockEntity_run_none (p : Pos) (s : St) (hm : s.beMap p = none) :
    ((removeBlockEntity p).run s).2 = rmT p s := by
  msimp [removeBlockEntity, hm]; rfl

theorem rmT_ticking (p : Pos) (s : St) : (rmT p s).tickingBE = s.tickingBE := by
  unfold rmT; split <;> rfl
theorem rmT_wr (p : Pos) (s : St) : (rmT p s).wr.size = s.wr.size := by
  unfold rmT; split <;> simp
theorem rmT_pend (p : Pos) (s : St) : (rmT p s).pendingT = s.pendingT := by
  unfold rmT; split <;> rfl

theorem J_beSetRemoved {s : St} (hJ : J s) (id : Nat) :
    J { s with bes := s.bes.modify id fun b => { b with removed := true } } :=
  J_beSet hJ id _ (fun _ => rfl) (fun b h1 h2 => ⟨h1, h2⟩) (fun b h => h) (fun b => Or.inl rfl)

theorem R1_removeBlockEntity (p : Pos) : Pres R1 (removeBlockEntity p) := by
  intro s
  cases hm : s.beMap p
  · rw [removeBlockEntity_run_none p s hm]
    refine r1_ofJ (rmT_ticking _ _) (by rw [rmT_wr]; exact Nat.le_refl _) (rmT_pend _ _) ?_
    intro hJ; exact J_rmT_J hJ p (by intro id h; rw [hm] at h; cases h)
  · rename_i id
    rw [removeBlockEntity_run_some p s id hm]
    refine r1_ofJ (rmT_ticking _ _) (by rw [rmT_wr]; exact Nat.le_refl _) (rmT_pend _ _) ?_
    intro hJ
    have h1 := J_beSetRemoved hJ id
    have hid := hJ.mapSize p id hm
    have h2 := J_clearMap h1 p (by
      intro id' h; simp only at h; rw [hm] at h; cases h
      rw [bes_modify_get, if_pos ⟨rfl, hid⟩])
    exact J_rmT_J h2 p (by intro id' h; simp [updFun] at h)


/-- J with the ticker requirement waived at the position q. -/
structure Jn (q : Pos) (s : St) : Prop where
  mapSize : ∀ p id, s.beMap p = some id → id < s.bes.size
  mapPos : ∀ p id, s.beMap p = some id → s.bes[id]!.pos = p
  mapMov : ∀ p id, s.beMap p = some id → s.bes[id]!.removed = false → (s.world p).isMoving = true
  prog : ∀ id, id < s.bes.size → s.bes[id]!.progress ≤ 2 ∧ s.bes[id]!.progressO ≤ s.bes[id]!.progress
  live : ∀ id, id < s.bes.size → s.bes[id]!.removed = false → s.bes[id]!.hasLevel = true →
    s.beMap s.bes[id]!.pos = some id
  cachedMov : ∀ id, id < s.bes.size → s.bes[id]!.cached.isMoving = true
  wrTA : ∀ w id, s.wr[w]! = some id → id < s.bes.size ∧ s.tickerAt s.bes[id]!.pos = some w
  tk : ∀ p id, p ≠ q → s.beMap p = some id → s.bes[id]!.removed = false → s.tickerAt p ≠ none
  tNodup : s.tickers.Nodup
  tLt : ∀ w ∈ s.tickers, w < s.wr.size

theorem J.toJn {s : St} (h : J s) (q : Pos) : Jn q s :=
  ⟨h.mapSize, h.mapPos, h.mapMov, h.prog, h.live, h.cachedMov, h.wrTA, fun p id _ h1 h2 => h.tk p id h1 h2,
   h.tNodup, h.tLt⟩

theorem Jn.toJ {s : St} {q : Pos} (h : Jn q s)
    (hq : ∀ id, s.beMap q = some id → s.bes[id]!.removed = false → s.tickerAt q ≠ none) : J s :=
  ⟨h.mapSize, h.mapPos, h.mapMov, h.prog, h.live, h.cachedMov, h.wrTA,
   fun p id h1 h2 => by by_cases hp : p = q; · subst hp; exact hq id h1 h2
                        · exact h.tk p id hp h1 h2, h.tNodup, h.tLt⟩

theorem wr_push_gt (a : Array (Option Nat)) (v : Option Nat) (j : Nat) (h : a.size < j) :
    (a.push v)[j]! = none := by
  apply wr_oob; simp; omega

/-- updateTicker, ticker already present: the wrapper is rebound. -/
theorem Jn_rebind {s : St} {q : Pos} (hJ : Jn q s) (id w : Nat) (hid : id < s.bes.size)
    (hw : s.tickerAt s.bes[id]!.pos = some w) :
    Jn q { s with wr := s.wr.set! w (some id) } := by
  refine ⟨hJ.mapSize, hJ.mapPos, hJ.mapMov, hJ.prog, hJ.live, hJ.cachedMov, ?_, hJ.tk, hJ.tNodup, ?_⟩
  · intro w' id' h
    simp only [wr_set_get] at h
    by_cases hc : w = w' ∧ w < s.wr.size
    · rw [if_pos hc] at h; cases h; obtain ⟨rfl, _⟩ := hc; exact ⟨hid, hw⟩
    · rw [if_neg hc] at h; exact hJ.wrTA w' id' h
  · intro w' hw'; simpa using hJ.tLt w' hw'

/-- updateTicker, fresh wrapper (not ticking). -/
theorem Jn_fresh {s : St} {q : Pos} (hJ : Jn q s) (id : Nat) (hid : id < s.bes.size)
    (hw : s.tickerAt s.bes[id]!.pos = none) (hq : s.bes[id]!.pos = q) :
    Jn q { s with wr := s.wr.push (some id), tickerAt := updFun s.tickerAt s.bes[id]!.pos (some s.wr.size),
                  tickers := s.tickers ++ [s.wr.size] } := by
  refine ⟨hJ.mapSize, hJ.mapPos, hJ.mapMov, hJ.prog, hJ.live, hJ.cachedMov, ?_, ?_, ?_, ?_⟩
  · intro w' id' h
    simp only at h ⊢
    by_cases hlt : w' < s.wr.size
    · rw [wr_push_get_lt _ _ _ hlt] at h
      obtain ⟨h1, h2⟩ := hJ.wrTA w' id' h
      refine ⟨h1, ?_⟩
      simp only [updFun]
      by_cases hp : s.bes[id']!.pos = s.bes[id]!.pos
      · exfalso; rw [hp, hw] at h2; cases h2
      · rw [if_neg hp]; exact h2
    · by_cases he : w' = s.wr.size
      · subst he; rw [wr_push_last] at h; cases h
        exact ⟨hid, by simp [updFun]⟩
      · rw [wr_push_gt _ _ _ (by omega)] at h; cases h
  · intro p id' hp h1 h2
    simp only [updFun]
    by_cases hc : p = s.bes[id]!.pos
    · rw [if_pos hc]; simp
    · rw [if_neg hc]; exact hJ.tk p id' hp h1 h2
  · simp only
    apply List.nodup_append.2 ⟨hJ.tNodup, (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩), ?_⟩
    intro a ha b hb
    simp at hb; subst hb
    have := hJ.tLt a ha; omega
  · intro w' hw'; simp only [Array.size_push] at *
    simp at hw'
    rcases hw' with h | h
    · have := hJ.tLt w' h; omega
    · omega


theorem moving_of {b : BS} (h : b.isMoving = true) : ∃ a f, b = .moving a f := by
  cases b <;> simp [BS.isMoving] at h ⊢

theorem updateTicker_run_some (id : Nat) (s : St) (a f) (hc : s.bes[id]!.cached = .moving a f) (w : Nat)
    (hw : s.tickerAt s.bes[id]!.pos = some w) :
    ((updateTicker id).run s).2 = { s with wr := s.wr.set! w (some id) } := by
  msimp [updateTicker, hc, hw]

theorem updateTicker_run_none (id : Nat) (s : St) (a f) (hc : s.bes[id]!.cached = .moving a f)
    (hw : s.tickerAt s.bes[id]!.pos = none) :
    ((updateTicker id).run s).2 =
      { s with wr := s.wr.push (some id), tickerAt := updFun s.tickerAt s.bes[id]!.pos (some s.wr.size),
               tickers := if s.tickingBE then s.tickers else s.tickers ++ [s.wr.size],
               pendingT := if s.tickingBE then s.pendingT ++ [s.wr.size] else s.pendingT } := by
  msimp [updateTicker, hc, hw]


theorem R1_updTicker {s : St} (hJ : J s) (id : Nat) (hid : id < s.bes.size)
    (hw : s.tickerAt s.bes[id]!.pos ≠ none) : R1 s ((updateTicker id).run s).2 := by
  obtain ⟨a, f, hc⟩ := moving_of (hJ.cachedMov id hid)
  cases hw' : s.tickerAt s.bes[id]!.pos
  · exact absurd hw' hw
  · rename_i w
    rw [updateTicker_run_some id s a f hc w hw']
    refine r1_ofJ rfl (by simp) rfl (fun hJ => ?_)
    exact (Jn_rebind (hJ.toJn s.bes[id]!.pos) id w hid hw').toJ (fun id' h1 h2 => hJ.tk _ id' h1 h2)

def R2 (s s' : St) : Prop :=
  s.tickingBE = false → J s → s'.tickingBE = s.tickingBE ∧ s.wr.size ≤ s'.wr.size ∧ J s' ∧ s'.pendingT = s.pendingT

theorem r2_refl (s : St) : R2 s s := fun _ h => ⟨rfl, Nat.le_refl _, h, rfl⟩
theorem r2_trans (a b c : St) : R2 a b → R2 b c → R2 a c := by
  intro h1 h2 ht hj
  obtain ⟨a1, a2, a3, a4⟩ := h1 ht hj
  obtain ⟨b1, b2, b3, b4⟩ := h2 (a1 ▸ ht) a3
  exact ⟨b1.trans a1, Nat.le_trans a2 b2, b3, b4.trans a4⟩
theorem R1.toR2 {s s' : St} (h : R1 s s') : R2 s s' := fun _ hj => h hj

structure Bok (b1 B : Array BE) (id : Nat) : Prop where
  size : B.size = b1.size
  pos : ∀ k : Nat, (B[k]! : BE).pos = (b1[k]! : BE).pos
  prog : ∀ k : Nat, (B[k]! : BE).progress = (b1[k]! : BE).progress ∧ (B[k]! : BE).progressO = (b1[k]! : BE).progressO
  cached : ∀ k : Nat, k < b1.size → (B[k]! : BE).cached.isMoving = true
  self : (B[id]! : BE).removed = false ∧ (B[id]! : BE).hasLevel = true
  other : ∀ k : Nat, k ≠ id → (B[k]! : BE).removed = true ∨
      ((B[k]! : BE).removed = (b1[k]! : BE).removed ∧ (B[k]! : BE).hasLevel = (b1[k]! : BE).hasLevel)

theorem Jn_install {s1 : St} (hJ : J s1) (p : Pos) {B : Array BE} (id : Nat) (hid : id < s1.bes.size)
    (hp : s1.bes[id]!.pos = p) (hmov : (s1.world p).isMoving = true) (hB : Bok s1.bes B id)
    (hfresh : ∀ q, s1.beMap q ≠ some id)
    (hprev : ∀ id', s1.beMap p = some id' → B[id']!.removed = true) :
    Jn p { s1 with bes := B, beMap := updFun s1.beMap p (some id) } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ.tNodup, hJ.tLt⟩
  · intro q id' h; simp only [updFun, hB.size] at h ⊢
    by_cases hq : q = p
    · rw [if_pos hq] at h; cases h; exact hid
    · rw [if_neg hq] at h; exact hJ.mapSize q id' h
  · intro q id' h; simp only [updFun] at h ⊢
    rw [hB.pos]
    by_cases hq : q = p
    · rw [if_pos hq] at h; cases h; exact hp.trans hq.symm
    · rw [if_neg hq] at h; exact hJ.mapPos q id' h
  · intro q id' h hr; simp only [updFun] at h hr ⊢
    by_cases hq : q = p
    · subst hq; exact hmov
    · rw [if_neg hq] at h
      have hne : id' ≠ id := fun e => hfresh q (e ▸ h)
      rcases hB.other id' hne with h1 | ⟨h1, _⟩
      · rw [h1] at hr; cases hr
      · rw [h1] at hr; exact hJ.mapMov q id' h hr
  · intro k hk; simp only [hB.size] at hk
    have := hJ.prog k hk
    rw [(hB.prog k).1, (hB.prog k).2]; exact this
  · intro id' hlt hr hl; simp only [hB.size] at hlt; simp only [updFun] at hr hl ⊢
    rw [hB.pos]
    by_cases he : id' = id
    · subst he; rw [hp]; simp
    · have hrB := hr
      rcases hB.other id' he with h1 | ⟨h1, h2⟩
      · rw [h1] at hr; cases hr
      · rw [h1] at hr; rw [h2] at hl
        have := hJ.live id' hlt hr hl
        by_cases hq : s1.bes[id']!.pos = p
        · exfalso; rw [hq] at this; have := hprev id' this; rw [this] at hrB; cases hrB
        · rw [if_neg hq]; exact this
  · intro k hk; simp only [hB.size] at hk; exact hB.cached k hk
  · intro w id' h; simp only [hB.size] at *
    obtain ⟨h1, h2⟩ := hJ.wrTA w id' h
    exact ⟨h1, by rw [hB.pos]; exact h2⟩
  · intro q id' hq h hr; simp only [updFun] at h hr ⊢
    rw [if_neg hq] at h
    have hne : id' ≠ id := fun e => hfresh q (e ▸ h)
    rcases hB.other id' hne with h1 | ⟨h1, _⟩
    · rw [h1] at hr; cases hr
    · rw [h1] at hr; exact hJ.tk q id' h hr


theorem sbe_run_not (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = false) :
    ((setBlockEntity id).run s).2 = ((updateTicker id).run s).2 := by
  msimp [setBlockEntity, St.get, h]

theorem sbe_run_none (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = true)
    (hp : s.beMap s.bes[id]!.pos = none) :
    ((setBlockEntity id).run s).2 = ((updateTicker id).run { s with
      bes := s.bes.modify id (fun b => { b with cached := s.world s.bes[id]!.pos, hasLevel := true, removed := false }),
      beMap := updFun s.beMap s.bes[id]!.pos (some id) }).2 := by
  msimp [setBlockEntity, St.get, h, hp]

theorem sbe_run_some (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = true)
    (j : Nat) (hp : s.beMap s.bes[id]!.pos = some j) (hj : j ≠ id) :
    ((setBlockEntity id).run s).2 = ((updateTicker id).run { s with
      bes := (s.bes.modify id (fun b => { b with cached := s.world s.bes[id]!.pos, hasLevel := true, removed := false })).modify j
               (fun b => { b with removed := true }),
      beMap := updFun s.beMap s.bes[id]!.pos (some id) }).2 := by
  msimp [setBlockEntity, St.get, h, hp, hj]

theorem sbe_run_eq (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = true)
    (hp : s.beMap s.bes[id]!.pos = some id) :
    ((setBlockEntity id).run s).2 = ((updateTicker id).run { s with
      bes := s.bes.modify id (fun b => { b with cached := s.world s.bes[id]!.pos, hasLevel := true, removed := false }),
      beMap := updFun s.beMap s.bes[id]!.pos (some id) }).2 := by
  msimp [setBlockEntity, St.get, h, hp]

theorem Bok_modify_rem {b1 B : Array BE} {id : Nat} (hB : Bok b1 B id) (j : Nat) (hj : j ≠ id) :
    Bok b1 (B.modify j fun b => { b with removed := true }) id := by
  have hg : ∀ k : Nat, ((B.modify j fun b => { b with removed := true })[k]! : BE) = B[k]! ∨
      ((B.modify j fun b => { b with removed := true })[k]! : BE) = { (B[k]! : BE) with removed := true } := by
    intro k; rcases modify_cases B j k (fun b => { b with removed := true }) with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_modify]; exact hB.size
  · intro k; rcases hg k with h | h <;> rw [h]; exact hB.pos k; exact hB.pos k
  · intro k; rcases hg k with h | h <;> rw [h]; exact hB.prog k; exact hB.prog k
  · intro k hk; rcases hg k with h | h <;> rw [h]; exact hB.cached k hk; exact hB.cached k hk
  · rcases hg id with h | h
    · rw [h]; exact hB.self
    · -- modify at j ≠ id leaves id untouched
      have : (B.modify j fun b => { b with removed := true })[id]! = B[id]! := by
        rw [bes_modify_get]; simp [hj]
      rw [this]; exact hB.self
  · intro k hk
    rcases hg k with h | h
    · rw [h]; exact hB.other k hk
    · rw [h]; left; rfl


def nbe (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : BE :=
  { pos := p, cached := c, moved := m, dir := d, extending := e, source := sc }

theorem newBE_run (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (s : St) :
    (newBE p c m d e sc).run s =
      (s.bes.size, { s with bes := s.bes.push (nbe p c m d e sc), log := .newBE s.bes.size :: s.log }) := by
  msimp [newBE, nbe]

theorem J_push {s : St} (hJ : J s) (b : BE) (hb : b.progress ≤ 2 ∧ b.progressO ≤ b.progress)
    (hc : b.cached.isMoving = true) (hl : b.hasLevel = false) (L : List Change) :
    J { s with bes := s.bes.push b, log := L } := by
  have hg : ∀ k : Nat, k < s.bes.size → (s.bes.push b)[k]! = s.bes[k]! := fun k hk => bes_push_get _ _ _ hk
  have hsz : (s.bes.push b).size = s.bes.size + 1 := Array.size_push _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ.tNodup, hJ.tLt⟩
  · intro q id h; simp only [hsz]; have := hJ.mapSize q id h; omega
  · intro q id h; have := hJ.mapSize q id h; simp only at h ⊢; rw [hg id this]; exact hJ.mapPos q id h
  · intro q id h hr; have := hJ.mapSize q id h; simp only at h hr ⊢; rw [hg id this] at hr; exact hJ.mapMov q id h hr
  · intro k hk; simp only [hsz] at hk
    by_cases h : k < s.bes.size
    · rw [hg k h]; exact hJ.prog k h
    · have : k = s.bes.size := by omega
      subst this; rw [bes_push_last]; exact hb
  · intro k hk hr hl'; simp only [hsz] at hk
    by_cases h : k < s.bes.size
    · simp only at hr hl' ⊢; rw [hg k h] at hr hl' ⊢; exact hJ.live k h hr hl'
    · have : k = s.bes.size := by omega
      subst this; simp only at hl'; rw [bes_push_last, hl] at hl'; cases hl'
  · intro k hk; simp only [hsz] at hk
    by_cases h : k < s.bes.size
    · rw [hg k h]; exact hJ.cachedMov k h
    · have : k = s.bes.size := by omega
      subst this; rw [bes_push_last]; exact hc
  · intro w id h; simp only at h ⊢
    obtain ⟨h1, h2⟩ := hJ.wrTA w id h
    rw [hg id h1]; exact ⟨by omega, h2⟩
  · intro q id h hr; have := hJ.mapSize q id h; simp only at h hr ⊢; rw [hg id this] at hr; exact hJ.tk q id h hr


theorem updTicker_Jn {s : St} {q : Pos} (hJ : Jn q s) (ht : s.tickingBE = false) (id : Nat)
    (hid : id < s.bes.size) (hq : s.bes[id]!.pos = q) :
    J ((updateTicker id).run s).2 ∧ ((updateTicker id).run s).2.pendingT = s.pendingT ∧
      s.wr.size ≤ ((updateTicker id).run s).2.wr.size ∧ ((updateTicker id).run s).2.tickingBE = s.tickingBE := by
  obtain ⟨a, f, hc⟩ := moving_of (hJ.cachedMov id hid)
  cases hw : s.tickerAt s.bes[id]!.pos
  · rw [updateTicker_run_none id s a f hc hw]
    refine ⟨?_, by simp [ht], by simp, rfl⟩
    have hF := (Jn_fresh hJ id hid hw hq).toJ (fun id' _ _ => by simp [updFun, hq])
    refine J_of_same ?_ hF
    exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [ht]⟩
  · rename_i w
    rw [updateTicker_run_some id s a f hc w hw]
    refine ⟨?_, rfl, by simp, rfl⟩
    exact (Jn_rebind hJ id w hid hw).toJ (fun id' _ _ => by simp; rw [← hq]; simp [hw])

theorem updTicker_basic (s : St) (id : Nat) :
    ((updateTicker id).run s).2.tickingBE = s.tickingBE ∧ s.wr.size ≤ ((updateTicker id).run s).2.wr.size := by
  cases hcc : s.bes[id]!.cached
  case moving a f =>
    cases hw : s.tickerAt s.bes[id]!.pos
    · rw [updateTicker_run_none id s a f hcc hw]; simp
    · rename_i w; rw [updateTicker_run_some id s a f hcc w hw]; simp
  all_goals
    have : ((updateTicker id).run s).2 = ((removeTicker s.bes[id]!.pos).run s).2 := by
      msimp [updateTicker, hcc]
    rw [this, removeTicker_run]
    exact ⟨rmT_ticking _ _, by rw [rmT_wr]; exact Nat.le_refl _⟩

theorem R2_tail {s sA : St} (id : Nat) (q : Pos) (h1 : sA.tickingBE = s.tickingBE)
    (h2 : s.wr.size ≤ sA.wr.size) (h3 : sA.pendingT = s.pendingT)
    (h4 : s.tickingBE = false → J s → Jn q sA ∧ id < sA.bes.size ∧ sA.bes[id]!.pos = q) :
    R2 s ((updateTicker id).run sA).2 := by
  obtain ⟨b1, b2⟩ := updTicker_basic sA id
  intro ht hJ
  obtain ⟨hn, hid, hq⟩ := h4 ht hJ
  obtain ⟨j1, j2, _, _⟩ := updTicker_Jn hn (h1.trans ht) id hid hq
  exact ⟨b1.trans h1, Nat.le_trans h2 b2, j1, j2.trans h3⟩

theorem Bok_install {b1 : Array BE} (id : Nat) (hid : id < b1.size) (st : BS) (hst : st.isMoving = true)
    (hc : ∀ k, k < b1.size → (b1[k]! : BE).cached.isMoving = true) :
    Bok b1 (b1.modify id fun b => { b with cached := st, hasLevel := true, removed := false }) id := by
  have hg : ∀ k : Nat, ((b1.modify id fun b => { b with cached := st, hasLevel := true, removed := false })[k]! : BE) = b1[k]! ∨
      ((b1.modify id fun b => { b with cached := st, hasLevel := true, removed := false })[k]! : BE) =
        { (b1[k]! : BE) with cached := st, hasLevel := true, removed := false } := by
    intro k; rcases modify_cases b1 id k (fun b => { b with cached := st, hasLevel := true, removed := false }) with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_modify]
  · intro k; rcases hg k with h | h <;> rw [h]
  · intro k; rcases hg k with h | h <;> (rw [h]; simp)
  · intro k hk; rcases hg k with h | h <;> rw [h]; exact hc k hk; exact hst
  · have : (b1.modify id fun b => { b with cached := st, hasLevel := true, removed := false })[id]! =
        { (b1[id]! : BE) with cached := st, hasLevel := true, removed := false } := by
      rw [bes_modify_get, if_pos ⟨rfl, hid⟩]
    rw [this]; exact ⟨rfl, rfl⟩
  · intro k hk
    right
    have : (b1.modify id fun b => { b with cached := st, hasLevel := true, removed := false })[k]! = b1[k]! := by
      rw [bes_modify_get]; simp [hk.symm]
    rw [this]; exact ⟨rfl, rfl⟩

theorem R2_newSBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (hc : c.isMoving = true) :
    Pres R2 (newBE p c m d e sc >>= setBlockEntity) := by
  intro s
  obtain ⟨s1, hs1⟩ : ∃ s1 : St, s1 = { s with bes := s.bes.push (nbe p c m d e sc), log := .newBE s.bes.size :: s.log } :=
    ⟨_, rfl⟩
  have e1 : ((newBE p c m d e sc >>= setBlockEntity).run s).2 = ((setBlockEntity s.bes.size).run s1).2 := by
    have : (newBE p c m d e sc >>= setBlockEntity).run s =
        (setBlockEntity ((newBE p c m d e sc).run s).1).run ((newBE p c m d e sc).run s).2 := rfl
    rw [this, newBE_run, hs1]
  rw [e1]
  have f_world : s1.world = s.world := by rw [hs1]
  have f_beMap : s1.beMap = s.beMap := by rw [hs1]
  have f_wr : s1.wr = s.wr := by rw [hs1]
  have f_tick : s1.tickingBE = s.tickingBE := by rw [hs1]
  have f_pend : s1.pendingT = s.pendingT := by rw [hs1]
  have f_bes : s1.bes = s.bes.push (nbe p c m d e sc) := by rw [hs1]
  have hsz1 : s1.bes.size = s.bes.size + 1 := by rw [f_bes]; simp
  have hid : s.bes.size < s1.bes.size := by omega
  have hpos : s1.bes[s.bes.size]!.pos = p := by rw [f_bes, bes_push_last]; rfl
  -- generic facts needed everywhere
  have hJ1 : J s → J s1 := fun hJ => by
    rw [hs1]; exact J_push hJ _ ⟨by simp [nbe], by simp [nbe]⟩ hc rfl _
  have hfresh : J s → ∀ q, s1.beMap q ≠ some s.bes.size := fun hJ q h => by
    rw [f_beMap] at h; have := hJ.mapSize q _ h; omega
  by_cases hb : (s1.world s1.bes[s.bes.size]!.pos).hasBE = true
  · -- the block entity is registered
    have hmov : (s1.world s1.bes[s.bes.size]!.pos).isMoving = true := by
      revert hb; cases s1.world s1.bes[s.bes.size]!.pos <;> simp [BS.hasBE, BS.isMoving]
    cases hprev : s1.beMap s1.bes[s.bes.size]!.pos with
    | none =>
      rw [sbe_run_none s1 s.bes.size hb hprev]
      refine R2_tail (s := s) s.bes.size s1.bes[s.bes.size]!.pos f_tick (by simp [f_wr]) f_pend ?_
      intro ht hJ
      have hJs1 := hJ1 hJ
      have hB := Bok_install s.bes.size hid (s1.world s1.bes[s.bes.size]!.pos) hmov hJs1.cachedMov
      have hjn := Jn_install hJs1 s1.bes[s.bes.size]!.pos s.bes.size hid rfl hmov hB (hfresh hJ)
        (by intro id' h; rw [hprev] at h; cases h)
      refine ⟨hjn, ?_, ?_⟩
      · simp only [hB.size]; exact hid
      · simp only; exact hB.pos _
    | some j =>
      by_cases hj : j = s.bes.size
      · rw [hj] at hprev
        rw [sbe_run_eq s1 s.bes.size hb hprev]
        refine R2_tail (s := s) s.bes.size s1.bes[s.bes.size]!.pos f_tick (by simp [f_wr]) f_pend ?_
        intro ht hJ
        exact absurd hprev (hfresh hJ _)
      · rw [sbe_run_some s1 s.bes.size hb j hprev hj]
        refine R2_tail (s := s) s.bes.size s1.bes[s.bes.size]!.pos f_tick (by simp [f_wr]) f_pend ?_
        intro ht hJ
        have hJs1 := hJ1 hJ
        have hB := Bok_modify_rem (Bok_install s.bes.size hid (s1.world s1.bes[s.bes.size]!.pos) hmov hJs1.cachedMov)
          j hj
        have hjn := Jn_install hJs1 s1.bes[s.bes.size]!.pos s.bes.size hid rfl hmov hB (hfresh hJ) (by
          intro id' h; rw [hprev] at h; cases h
          have hjlt := hJs1.mapSize _ _ hprev
          rw [bes_modify_get _ j j, if_pos ⟨rfl, by rw [Array.size_modify]; exact hjlt⟩])
        refine ⟨hjn, ?_, ?_⟩
        · simp only [hB.size]; exact hid
        · simp only; exact hB.pos _
  · have hb' : (s1.world s1.bes[s.bes.size]!.pos).hasBE = false := by simpa using hb
    rw [sbe_run_not s1 s.bes.size hb']
    refine R2_tail (s := s) s.bes.size s1.bes[s.bes.size]!.pos f_tick (by simp [f_wr]) f_pend ?_
    intro ht hJ
    exact ⟨(hJ1 hJ).toJn _, hid, rfl⟩


/-! ## R1 primitives -/

def SameAll (s s' : St) : Prop := SameJ s s' ∧ s'.tickingBE = s.tickingBE ∧ s'.pendingT = s.pendingT

theorem R1.of_same {s s' : St} (h : SameAll s s') : R1 s s' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact r1_ofJ h2 (by rw [h1.2.2.2.1]; exact Nat.le_refl _) h3 (J_of_same h1)

theorem r1_getS (p : Pos) : Pres R1 (getS p) := fun s => r1_refl s
theorem r1_beOf (id : Nat) : Pres R1 (beOf id) := fun s => r1_refl s

theorem r1_setOos (r : String) : Pres R1 (setOos r) := by
  intro s; unfold setOos; show R1 s (if s.oos.isNone then _ else s)
  split
  · exact R1.of_same ⟨sameJ_refl _, rfl, rfl⟩
  · exact r1_refl s

theorem r1_scheduleTick (p : Pos) (t : BType) (d : Int) : Pres R1 (scheduleTick p t d) :=
  fun s => R1.of_same ⟨sameJ_refl _, rfl, rfl⟩
theorem r1_blockEvent (e : BEvent) : Pres R1 (blockEvent e) :=
  fun s => R1.of_same ⟨sameJ_refl _, rfl, rfl⟩

theorem r1_beSet (id : Nat) (f : BE → BE)
    (hpos : ∀ b, (f b).pos = b.pos)
    (hprog : ∀ b, b.progress ≤ 2 → b.progressO ≤ b.progress → (f b).progress ≤ 2 ∧ (f b).progressO ≤ (f b).progress)
    (hcached : ∀ b, b.cached.isMoving = true → (f b).cached.isMoving = true)
    (hrem : ∀ b, (f b).removed = true ∨ ((f b).removed = b.removed ∧ (f b).hasLevel = b.hasLevel)) :
    Pres R1 (beSet id f) := by
  intro s
  have : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [this]
  exact r1_ofJ rfl (Nat.le_refl _) rfl (fun hJ => J_beSet hJ id f hpos hprog hcached hrem)

theorem r1_beSet_prog2 (id : Nat) : Pres R1 (beSet id fun b => { b with progress := 2, progressO := 2 }) :=
  r1_beSet id _ (fun _ => rfl) (fun _ _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun _ h => h)
    (fun _ => Or.inr ⟨rfl, rfl⟩)
theorem r1_beSet_removed (id : Nat) : Pres R1 (beSet id fun b => { b with removed := true }) :=
  r1_beSet id _ (fun _ => rfl) (fun _ h1 h2 => ⟨h1, h2⟩) (fun _ h => h) (fun _ => Or.inl rfl)
theorem r1_beSet_tick1 (id : Nat) (gt : Int) :
    Pres R1 (beSet id fun b => { b with lastTicked := gt, progressO := b.progress }) :=
  r1_beSet id _ (fun _ => rfl) (fun _ h1 _ => ⟨h1, Nat.le_refl _⟩) (fun _ h => h) (fun _ => Or.inr ⟨rfl, rfl⟩)
theorem r1_beSet_tick2 (id : Nat) :
    Pres R1 (beSet id fun b => { b with progress := min (b.progress + 1) 2 }) :=
  r1_beSet id _ (fun _ => rfl) (fun b h1 h2 => ⟨by simp; omega, by simp; omega⟩) (fun _ h => h)
    (fun _ => Or.inr ⟨rfl, rfl⟩)


set_option hygiene false in
macro "r1_basic" : tactic => `(tactic| first
  | with_reducible exact r1_getS _
  | with_reducible exact r1_beOf _
  | with_reducible exact r1_setOos _
  | with_reducible exact r1_scheduleTick _ _ _
  | with_reducible exact r1_blockEvent _
  | with_reducible exact r1_beSet_prog2 _
  | with_reducible exact r1_beSet_removed _
  | with_reducible exact r1_beSet_tick1 _ _
  | with_reducible exact r1_beSet_tick2 _
  | with_reducible exact R1_removeBlockEntity _
  | with_reducible exact R1_getBE _
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure r1_refl _
  | with_reducible exact pres_get r1_refl
  | with_reducible refine pres_bind r1_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list r1_refl r1_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list r1_refl r1_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list r1_refl r1_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); exact R1.of_same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩)
  | dsimp only
  | split)

theorem r1_playNote (st p) : Pres R1 (playNote st p) := by
  unfold playNote
  repeat' r1_basic

theorem r1_updateShape (st p d np ns) : Pres R1 (updateShape st p d np ns) := by
  unfold updateShape
  repeat' r1_basic

theorem r1_updateFromNeighbourShapes (st p) : Pres R1 (updateFromNeighbourShapes st p) :=
  pres_foldlM_list r1_refl r1_trans _ _ (fun _ _ =>
    pres_bind r1_trans (pres_bind r1_trans (pres_get r1_refl) (fun _ => pres_pure r1_refl _))
      (fun _ => r1_updateShape _ _ _ _ _))

def Eng1 (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres R1 (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres R1 (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres R1 (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres R1 (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres R1 (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres R1 (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres R1 (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres R1 (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres R1 (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres R1 (addAndRun n a0)) ∧
    (Pres R1 (runUpdates n)) ∧
    (Pres R1 (innerRun n)) ∧
    (∀ a0, Pres R1 (runNext n a0)) ∧
    (∀ a0 a1, Pres R1 (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres R1 (checkIfExtend n a0 a1)) ∧
    (∀ a0, Pres R1 (beFinalTick n a0)) ∧
    (∀ a0, Pres R1 (beTick n a0)) ∧
    (∀ a0 a1, Pres R1 (blockTick n a0 a1))

theorem r1_outOfFuel {α} [Inhabited α] : Pres R1 (outOfFuel : M α) :=
  pres_bind r1_trans (r1_setOos _) (fun _ => pres_pure r1_refl _)

theorem eng1_zero : Eng1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact r1_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact r1_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact r1_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact r1_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact r1_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact r1_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact r1_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact r1_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact r1_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact r1_outOfFuel
  · rw [runUpdates.eq_1]; exact r1_outOfFuel
  · rw [innerRun.eq_1]; exact r1_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact r1_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact r1_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact r1_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact r1_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact r1_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact r1_outOfFuel

set_option hygiene false in
macro "r1_step" : tactic => `(tactic| first
  | with_reducible exact r1_playNote _ _
  | with_reducible exact r1_updateFromNeighbourShapes _ _
  | with_reducible exact r1_updateShape _ _ _ _ _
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
  | with_reducible exact h15 _
  | with_reducible exact h16 _
  | with_reducible exact h17 _ _
  | r1_basic)

/-! ## World-blind relation for the hole in chunkSet -/

def R1W (W : Pos → BS) (s s' : St) : Prop :=
  s'.world = s.world ∧ s'.tickingBE = s.tickingBE ∧ s.wr.size ≤ s'.wr.size ∧ s'.pendingT = s.pendingT ∧
    (Jw W s → Jw W s')

theorem rw_refl (W) (s : St) : R1W W s s := ⟨rfl, rfl, Nat.le_refl _, rfl, id⟩
theorem rw_trans (W) (a b c : St) : R1W W a b → R1W W b c → R1W W a c := by
  rintro ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
  exact ⟨k1.trans h1, k2.trans h2, Nat.le_trans h3 k3, k4.trans h4, fun j => k5 (h5 j)⟩

theorem rw_removeBlockEntity (W) (p : Pos) : Pres (R1W W) (removeBlockEntity p) := by
  intro s
  cases hm : s.beMap p
  · rw [removeBlockEntity_run_none p s hm]
    refine ⟨(by unfold rmT; split <;> rfl), rmT_ticking _ _, by rw [rmT_wr]; exact Nat.le_refl _, rmT_pend _ _, ?_⟩
    intro hJ; exact J_rmT hJ p (by intro id h; rw [hm] at h; cases h)
  · rename_i id
    rw [removeBlockEntity_run_some p s id hm]
    refine ⟨(by unfold rmT; split <;> rfl), rmT_ticking _ _, by rw [rmT_wr]; exact Nat.le_refl _, rmT_pend _ _, ?_⟩
    intro hJ
    have h1 := J_beSet hJ id (fun b => { b with removed := true }) (fun _ => rfl) (fun b h1 h2 => ⟨h1, h2⟩) (fun b h => h) (fun b => Or.inl rfl)
    have hid := hJ.mapSize p id hm
    have h2 := J_clearMap h1 p (by
      intro id' h; simp only at h; rw [hm] at h; cases h
      rw [bes_modify_get, if_pos ⟨rfl, hid⟩])
    exact J_rmT h2 p (by intro id' h; simp [updFun] at h)

theorem rw_beSet (W) (id : Nat) (f : BE → BE)
    (hpos : ∀ b, (f b).pos = b.pos)
    (hprog : ∀ b, b.progress ≤ 2 → b.progressO ≤ b.progress → (f b).progress ≤ 2 ∧ (f b).progressO ≤ (f b).progress)
    (hcached : ∀ b, b.cached.isMoving = true → (f b).cached.isMoving = true)
    (hrem : ∀ b, (f b).removed = true ∨ ((f b).removed = b.removed ∧ (f b).hasLevel = b.hasLevel)) :
    Pres (R1W W) (beSet id f) := by
  intro s
  have : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [this]
  exact ⟨rfl, rfl, Nat.le_refl _, rfl, fun hJ => J_beSet hJ id f hpos hprog hcached hrem⟩

theorem rw_setOos (W) (r : String) : Pres (R1W W) (setOos r) := by
  intro s; unfold setOos; show R1W W s (if s.oos.isNone then _ else s)
  split
  · exact ⟨rfl, rfl, Nat.le_refl _, rfl, fun h => Jw_of_same (s := s) ⟨rfl, rfl, rfl, rfl, rfl⟩ h⟩
  · exact rw_refl W s


def PresC (qq : Pos) (W : Pos → BS) {α} (m : M α) : Prop :=
  ∀ s : St, ¬ (s.world qq).isMoving = true → R1W W s (m.run s).2

theorem presC_lift {qq W} {α} {m : M α} (h : Pres (R1W W) m) : PresC qq W m := fun s _ => h s

theorem presC_bind {qq W} {α β} {x : M α} {f : α → M β} (hx : PresC qq W x) (hf : ∀ a, PresC qq W (f a)) :
    PresC qq W (x >>= f) := by
  intro s hs
  have h1 := hx s hs
  exact rw_trans W _ _ _ h1 (hf _ _ (by rw [h1.1]; exact hs))

theorem presC_getS {qq W} {f : BS → M Unit} (hf : ∀ r, ¬ r.isMoving = true → PresC qq W (f r)) :
    PresC qq W (getS qq >>= f) := fun s hs => hf (s.world qq) hs s hs

theorem beOf_bind {R : St → St → Prop} {α} (id : Nat) {f : BE → M α} {s : St}
    (h : R s ((f s.bes[id]!).run s).2) : R s ((beOf id >>= f).run s).2 := h

theorem bft_nm (W : Pos → BS) (k id : Nat) (s : St) (hnm : ¬ (s.world s.bes[id]!.pos).isMoving = true) :
    R1W W s ((beFinalTick (k+1) id).run s).2 := by
  rw [beFinalTick.eq_def]
  dsimp (config := {zeta := false}) only
  refine beOf_bind id ?_
  dsimp only
  split
  · refine (fun (h : PresC (s.bes[id]!.pos) W _) => h s hnm) ?_
    refine presC_bind (presC_lift (rw_beSet W _ _ (fun _ => rfl) (fun _ _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩)
      (fun _ h => h) (fun _ => Or.inr ⟨rfl, rfl⟩))) (fun _ => ?_)
    refine presC_bind (presC_lift (rw_removeBlockEntity W _)) (fun _ => ?_)
    refine presC_bind (presC_lift (rw_beSet W _ (fun b => { b with removed := true }) (fun _ => rfl)
      (fun _ h1 h2 => ⟨h1, h2⟩) (fun _ h => h) (fun _ => Or.inl rfl))) (fun _ => ?_)
    refine presC_getS (fun r hr => ?_)
    cases r
    all_goals first
      | (exact absurd rfl hr)
      | exact presC_lift (fun s => rw_refl W s)
  · exact rw_refl W s


theorem bind_run {α β} (x : M α) (f : α → M β) (s : St) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem getBE_run_none (p : Pos) (s : St) (hm : s.beMap p = none) : (getBE p).run s = (none, s) := by
  msimp [getBE, hm]
theorem getBE_run_rem (p : Pos) (s : St) (id : Nat) (hm : s.beMap p = some id) (hr : s.bes[id]!.removed = true) :
    (getBE p).run s = (none, { s with beMap := updFun s.beMap p none }) := by
  msimp [getBE, hm, hr]
theorem getBE_run_live (p : Pos) (s : St) (id : Nat) (hm : s.beMap p = some id) (hr : ¬ s.bes[id]!.removed = true) :
    (getBE p).run s = (some id, s) := by
  msimp [getBE, hm, hr]

theorem rw_outOfFuel (W) {α} [Inhabited α] : Pres (R1W W) (outOfFuel : M α) :=
  pres_bind (rw_trans W) (rw_setOos W _) (fun _ => pres_pure (rw_refl W) _)

theorem hole_seg1 (W : Pos → BS) (n : Nat) (p : Pos) (s : St) (hJw : Jw W s)
    (hnm : ¬ (s.world p).isMoving = true) :
    R1W W s ((getBE p >>= fun l => match l with | some id => beFinalTick n id | none => pure ()).run s).2 := by
  cases hm : s.beMap p
  · rw [bind_run, getBE_run_none p s hm]; exact rw_refl W s
  · rename_i id
    by_cases hr : s.bes[id]!.removed = true
    · rw [bind_run, getBE_run_rem p s id hm hr]
      exact ⟨rfl, rfl, Nat.le_refl _, rfl, fun h => J_clearMap h p (by intro id' h; rw [hm] at h; cases h; exact hr)⟩
    · rw [bind_run, getBE_run_live p s id hm hr]
      show R1W W s ((beFinalTick n id).run s).2
      cases n with
      | zero => rw [beFinalTick.eq_1]; exact rw_outOfFuel W s
      | succ k =>
        apply bft_nm
        rw [hJw.mapPos p id hm]; exact hnm


def fkW (w : Pos → BS) (p : Pos) : Pos → BS := updFun w p (BS.moving false .north)

theorem Jw_rew {W W' : Pos → BS} {s : St} (hJ : Jw W s)
    (h : ∀ q id, s.beMap q = some id → s.bes[id]!.removed = false → (W' q).isMoving = true) : Jw W' s :=
  ⟨hJ.mapSize, hJ.mapPos, h, hJ.prog, hJ.live, hJ.cachedMov, hJ.wrTA, hJ.tk, hJ.tNodup, hJ.tLt⟩

theorem J_of_hole {w : Pos → BS} {p : Pos} {s' : St} (hJw : Jw (fkW w p) s')
    (hw : ∀ q, q ≠ p → s'.world q = w q) (hmap : s'.beMap p = none) : J s' := by
  refine Jw_rew hJw (fun q id hq hr => ?_)
  by_cases hqp : q = p
  · subst hqp; rw [hmap] at hq; cases hq
  · have := hJw.mapMov q id hq hr
    simp only [fkW, updFun, if_neg hqp] at this
    rw [hw q hqp]; exact this

theorem rbe_clear (p : Pos) (s : St) : ((removeBlockEntity p).run s).2.beMap p = none := by
  cases hm : s.beMap p
  · rw [removeBlockEntity_run_none p s hm]; unfold rmT; split <;> simpa using hm
  · rename_i id
    rw [removeBlockEntity_run_some p s id hm]; unfold rmT; split <;> simp [updFun]

theorem hole_finish {s s1 sa : St} {p : Pos} {st : BS} (hJ : J s)
    (h1 : s1.world = updFun s.world p st) (hti : s1.tickingBE = s.tickingBE) (hwr : s.wr.size ≤ s1.wr.size)
    (hpe : s1.pendingT = s.pendingT) (hJw : J s → Jw (fkW s.world p) s1)
    (ha : R1W (fkW s.world p) s1 sa) : R1 s ((removeBlockEntity p).run sa).2 := by
  have hb := rw_removeBlockEntity (fkW s.world p) p sa
  have hab := rw_trans _ _ _ _ ha hb
  obtain ⟨a1, a2, a3, a4, a5⟩ := hab
  intro hJ'
  refine ⟨a2.trans hti, Nat.le_trans hwr a3, ?_, a4.trans hpe⟩
  refine J_of_hole (w := s.world) (p := p) (a5 (hJw hJ')) (fun q hq => ?_) (rbe_clear p sa)
  rw [a1, h1]; simp [updFun, hq]


/-! ## The hole: chunkSet after the raw write -/

def holeK {β} (n : Nat) (p : Pos) (flags : Nat) (old st : BS) (k : M β) : M β :=
  if (old.btype != st.btype && old.hasBE) = true then
    have jpr : Unit → M β := fun _ => do removeBlockEntity p; k
    if (!bit flags 256) = true then do
      let l ← getBE p
      match l with
      | some id => do beFinalTick n id; jpr ()
      | none => jpr ()
    else jpr ()
  else k

def chunkTail (n : Nat) (p : Pos) (flags : Nat) (old st : BS) : M (Option BS) := do
  let changed := old.btype != st.btype
  let moved := bit flags 64
  if changed && (bit flags 1 || moved) then affectRemoval n old p moved
  if (← getS p).btype != st.btype then return none
  if !bit flags 512 then onPlace n st p old moved
  if st.hasBE && (← getS p).btype == st.btype then
    match ← getBE p with
    | none => pure ()
    | some id => do beSet id fun b => { b with cached := st }; updateTicker id
  return some old

theorem chunkSet_eq (n : Nat) (site p st flags) :
    chunkSet (n+1) site p st flags = (do
      let old ← getS p
      if (old == st) = true then pure none
      else do
        writeCell site p old st
        holeK n p flags old st (chunkTail n p flags old st)) := by
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  rfl

theorem hasBE_iff (b : BS) : b.hasBE = true ↔ b.isMoving = true := by
  cases b <;> simp [BS.hasBE, BS.isMoving]

theorem btype_moving (b : BS) : b.btype = .moving ↔ b.isMoving = true := by
  cases b with
  | piston s f e => cases s <;> simp [BS.btype, BS.isMoving]
  | _ => simp [BS.btype, BS.isMoving]

theorem hole_eq {β} (n : Nat) (p : Pos) (X : M β) :
    (getBE p >>= fun l => match l with | some id => beFinalTick n id >>= fun _ => X | none => X) =
    (getBE p >>= fun l => match l with | some id => beFinalTick n id | none => pure ()) >>= fun _ => X := by
  rw [bind_assoc]; congr 1; funext l; cases l <;> simp

theorem holeK_r1 {β} (n : Nat) (p : Pos) (flags : Nat) (site : Site) (old st : BS) (k : M β) (hk : Pres R1 k) (s s1 : St)
    (hJ : J s) (hold : s.world p = old) (hs1 : s1 = { s with world := updFun s.world p st, log := Change.write p old st site :: s.log }) :
    R1 s ((holeK n p flags old st k).run s1).2 := by
  have f_ti : s1.tickingBE = s.tickingBE := by rw [hs1]
  have f_wr : s1.wr = s.wr := by rw [hs1]
  have f_pe : s1.pendingT = s.pendingT := by rw [hs1]
  have f_w : s1.world = updFun s.world p st := by rw [hs1]
  have f_same : s1.bes = s.bes ∧ s1.beMap = s.beMap ∧ s1.wr = s.wr ∧ s1.tickerAt = s.tickerAt ∧ s1.tickers = s.tickers := by
    rw [hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hJw : J s → Jw (fkW s.world p) s1 := fun h =>
    Jw_of_same f_same (Jw_rew h (fun q id hq hr => by
      by_cases hqp : q = p
      · subst hqp; simp [fkW, updFun, BS.isMoving]
      · simp only [fkW, updFun, if_neg hqp]; exact h.mapMov q id hq hr))
  have hwr : s.wr.size ≤ s1.wr.size := by rw [f_wr]; exact Nat.le_refl _
  unfold holeK
  by_cases c1 : (old.btype != st.btype && old.hasBE) = true
  · rw [if_pos c1]
    have c1' : ¬ old.btype = st.btype ∧ old.hasBE = true := by simpa using c1
    have hstn : ¬ (s1.world p).isMoving = true := by
      rw [f_w]; simp only [updFun, if_true]
      intro hm; apply c1'.1
      have h1 := (btype_moving st).2 hm
      have h2 := (btype_moving old).2 ((hasBE_iff old).1 c1'.2)
      rw [h1, h2]
    dsimp only
    by_cases c2 : (!bit flags 256) = true
    · rw [if_pos c2, hole_eq, bind_run, bind_run]
      have ha := hole_seg1 (fkW s.world p) n p s1 (hJw hJ) hstn
      exact r1_trans _ _ _ (hole_finish hJ f_w f_ti hwr f_pe hJw ha) (hk _)
    · rw [if_neg c2, bind_run]
      exact r1_trans _ _ _ (hole_finish hJ f_w f_ti hwr f_pe hJw (rw_refl _ s1)) (hk _)
  · rw [if_neg c1]
    have hJ1 : J s1 := by
      have := hJw hJ
      refine Jw_rew this (fun q id hq hr => ?_)
      rw [f_w]
      by_cases hqp : q = p
      · subst hqp
        simp only [updFun, if_true]
        have hm := hJ.mapMov q id (by rw [← (f_same.2.1)]; exact hq) (by rw [← f_same.1]; exact hr)
        rw [hold] at hm
        have c1' : old.btype = st.btype ∨ old.hasBE = false := by
          by_cases h : old.btype = st.btype
          · exact Or.inl h
          · right; cases hb : old.hasBE
            · rfl
            · exfalso; apply c1; simp [h, hb]
        have hbe : old.hasBE = true := (hasBE_iff old).2 hm
        rcases c1' with h | h
        · exact (btype_moving st).1 (h ▸ (btype_moving old).2 hm)
        · rw [hbe] at h; cases h
      · simp only [updFun, if_neg hqp]
        refine hJ.mapMov q id (by rw [← f_same.2.1]; exact hq) (by rw [← f_same.1]; exact hr)
    exact r1_trans _ _ _ (fun _ => ⟨f_ti, hwr, hJ1, f_pe⟩) (hk _)


theorem r1_getBE_upd {α} (p : Pos) (st : BS) (hst : st.isMoving = true) {k : Unit → M α}
    (hk : ∀ r, Pres R1 (k r)) :
    Pres R1 (getBE p >>= fun l => match l with
      | none => k ()
      | some id => beSet id (fun b => { b with cached := st }) >>= fun _ => (updateTicker id >>= fun r => k r)) := by
  intro s
  cases hm : s.beMap p
  · rw [bind_run, getBE_run_none p s hm]; exact hk () s
  · rename_i id
    by_cases hr : s.bes[id]!.removed = true
    · rw [bind_run, getBE_run_rem p s id hm hr]
      exact r1_trans _ _ _ (r1_ofJ (s' := { s with beMap := updFun s.beMap p none }) rfl (Nat.le_refl _) rfl (fun hJ => J_clearMap hJ p
        (by intro id' h; rw [hm] at h; cases h; exact hr))) (hk () _)
    · rw [bind_run, getBE_run_live p s id hm hr]
      show R1 s (((beSet id (fun b => { b with cached := st }) >>= fun _ => (updateTicker id >>= fun r => k r))).run s).2
      rw [bind_run, bind_run]
      have e1 : ((beSet id (fun b => { b with cached := st })).run s).2 =
          { s with bes := s.bes.modify id (fun b => { b with cached := st }) } := by msimp [beSet]
      rw [e1]
      obtain ⟨tb, wb⟩ := updTicker_basic { s with bes := s.bes.modify id (fun b => { b with cached := st }) } id
      refine r1_trans _ _ _ ?_ (hk _ _)
      intro hJ
      have hid := hJ.mapSize p id hm
      have hJb := J_beSet (W := s.world) hJ id (fun b => { b with cached := st }) (fun _ => rfl)
        (fun b h1 h2 => ⟨h1, h2⟩) (fun _ _ => hst) (fun _ => Or.inr ⟨rfl, rfl⟩)
      have hpos : ({ s with bes := s.bes.modify id (fun b => { b with cached := st }) } : St).bes[id]!.pos = p := by
        show (s.bes.modify id (fun b => { b with cached := st }))[id]!.pos = p
        rw [bes_modify_get, if_pos ⟨rfl, hid⟩]; exact hJ.mapPos p id hm
      have hw : ({ s with bes := s.bes.modify id (fun b => { b with cached := st }) } : St).tickerAt
          ({ s with bes := s.bes.modify id (fun b => { b with cached := st }) } : St).bes[id]!.pos ≠ none := by
        rw [hpos]; exact hJ.tk p id hm (by simpa using hr)
      have hid' : id < ({ s with bes := s.bes.modify id (fun b => { b with cached := st }) } : St).bes.size := by
        simp [Array.size_modify]; exact hid
      have := R1_updTicker hJb id hid' hw
      obtain ⟨_, _, j, pe⟩ := this hJb
      exact ⟨tb, wb, j, pe⟩


theorem r1_getBE_upd2 {α} (p : Pos) (st : BS) (hst : st.isMoving = true) {k : M α} (hk : Pres R1 k) :
    Pres R1 (getBE p >>= fun l => match l with
      | none => k
      | some id => beSet id (fun b => { b with cached := st }) >>= fun _ => (updateTicker id >>= fun _ => k)) :=
  r1_getBE_upd p st hst (k := fun _ => k) (fun _ => hk)

theorem mov_of_cond {st : BS} {b : Bool} (h : (st.hasBE && b) = true) : st.isMoving = true := by
  have h' := h; simp at h'
  exact (hasBE_iff st).1 h'.1

theorem pres_ite_dep {R : St → St → Prop} {α} {c : Prop} [Decidable c] {a b : M α}
    (ha : c → Pres R a) (hb : ¬ c → Pres R b) : Pres R (if c then a else b) := by
  by_cases h : c
  · simp only [h, if_true]; exact ha h
  · simp only [h, if_false]; exact hb h

set_option hygiene false in
macro "r1_step2" : tactic => `(tactic| first
  | refine r1_getBE_upd _ _ (mov_of_cond ‹_›) (k := ‹Unit → M (Option BS)›) (fun _ => ?_)
  | refine r1_getBE_upd2 _ _ (mov_of_cond ‹_›) ?_
  | with_reducible refine pres_ite_dep (fun _ => ?_) (fun _ => ?_)
  | r1_step)

theorem chunkTail_r1 (n : Nat) (ih : Eng1 n) (p : Pos) (flags : Nat) (old st : BS) :
    Pres R1 (chunkTail n p flags old st) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := ih
  unfold chunkTail
  repeat' r1_step2


theorem writeCell_run (site : Site) (p : Pos) (old new : BS) (s : St) :
    (writeCell site p old new).run s =
      ((), { s with world := updFun s.world p new, log := Change.write p old new site :: s.log }) := by
  msimp [writeCell]

theorem chunkSet_r1 (n : Nat) (ih : Eng1 n) (site : Site) (p : Pos) (st : BS) (flags : Nat) :
    Pres R1 (chunkSet (n+1) site p st flags) := by
  intro s
  rw [chunkSet_eq, bind_run]
  have e0 : (getS p).run s = (s.world p, s) := rfl
  rw [e0]
  dsimp only
  by_cases h : (s.world p == st) = true
  · rw [if_pos h]; exact r1_refl s
  · rw [if_neg h, bind_run, writeCell_run]
    intro hJ
    exact holeK_r1 n p flags site (s.world p) st _ (chunkTail_r1 n ih p flags (s.world p) st) s _ hJ rfl rfl hJ


set_option maxHeartbeats 2000000 in
theorem eng1_succ (n : Nat) (ih : Eng1 n) : Eng1 (n+1) := by
  have hc := chunkSet_r1 n ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := ih
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1 a2 a3; exact hc a0 a1 a2 a3
  · intro a0 a1 a2 a3; rw [onPlace.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1 a2; rw [affectRemoval.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1 a2; rw [destroyBlock.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1; rw [updateNeighborsAt.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0; rw [addAndRun.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · rw [runUpdates.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · rw [innerRun.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0; rw [runNext.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1; rw [updateNeighborsInFront.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1; rw [checkIfExtend.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0; rw [beFinalTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0; rw [beTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step
  · intro a0 a1; rw [blockTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' r1_step




theorem eng1 (n : Nat) : Eng1 n := by
  induction n with
  | zero => exact eng1_zero
  | succ n ih => exact eng1_succ n ih

/-! ## Phase 2 functions: triggerEvent / moveBlocks (R2) -/

theorem presR2 {α} {m : M α} (h : Pres R1 m) : Pres R2 m := fun s => (h s).toR2

theorem R2_newSBE_k {β} (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (hc : c.isMoving = true) {k : M β}
    (hk : Pres R2 k) : Pres R2 (newBE p c m d e sc >>= fun id => setBlockEntity id >>= fun _ => k) := by
  have : (newBE p c m d e sc >>= fun id => setBlockEntity id >>= fun _ => k) =
      ((newBE p c m d e sc >>= setBlockEntity) >>= fun _ => k) := (bind_assoc _ _ _).symm
  rw [this]
  exact pres_bind r2_trans (R2_newSBE p c m d e sc hc) (fun _ => hk)

set_option hygiene false in
macro "r2_basic" : tactic => `(tactic| first
  | with_reducible exact presR2 (r1_getS _)
  | with_reducible exact presR2 (r1_beOf _)
  | with_reducible exact presR2 (r1_setOos _)
  | with_reducible exact presR2 (r1_scheduleTick _ _ _)
  | with_reducible exact presR2 (r1_blockEvent _)
  | with_reducible exact presR2 (R1_getBE _)
  | with_reducible exact presR2 (R1_removeBlockEntity _)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure r2_refl _
  | with_reducible exact pres_get r2_refl
  | with_reducible refine R2_newSBE_k _ _ _ _ _ _ (by first | rfl | simp [BS.isMoving]) ?_
  | with_reducible refine pres_bind r2_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list r2_refl r2_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list r2_refl r2_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list r2_refl r2_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); exact (R1.of_same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩).toR2)
  | dsimp only
  | split)

def Eng2 (n : Nat) : Prop :=
  (∀ a0 a1 a2 a3, Pres R2 (triggerEvent n a0 a1 a2 a3)) ∧ (∀ a0 a1 a2 a3, Pres R2 (moveBlocks n a0 a1 a2 a3))

theorem r2_outOfFuel {α} [Inhabited α] : Pres R2 (outOfFuel : M α) := presR2 r1_outOfFuel

theorem eng2_zero : Eng2 0 := by
  refine ⟨?_, ?_⟩
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact r2_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact r2_outOfFuel

set_option hygiene false in
macro "r2_step" : tactic => `(tactic| first
  | with_reducible exact presR2 (r1_updateFromNeighbourShapes _ _)
  | with_reducible exact presR2 (g0 _ _ _ _ _)
  | with_reducible exact presR2 (g1 _ _ _ _)
  | with_reducible exact presR2 (g2 _ _ _ _)
  | with_reducible exact presR2 (g3 _ _ _)
  | with_reducible exact presR2 (g4 _ _ _ _)
  | with_reducible exact presR2 (g5 _ _ _ _ _)
  | with_reducible exact presR2 (g6 _ _ _)
  | with_reducible exact presR2 (g7 _ _)
  | with_reducible exact presR2 (g8 _ _ _ _)
  | with_reducible exact presR2 (g9 _)
  | with_reducible exact presR2 (g12 _)
  | with_reducible exact presR2 (g13 _ _)
  | with_reducible exact presR2 (g14 _ _)
  | with_reducible exact presR2 (g15 _)
  | with_reducible exact presR2 (g16 _)
  | with_reducible exact presR2 (g17 _ _)
  | with_reducible exact t0 _ _ _ _
  | with_reducible exact t1 _ _ _ _
  | r2_basic)

set_option maxHeartbeats 4000000 in
theorem eng2_succ (n : Nat) (ih : Eng2 n) : Eng2 (n+1) := by
  obtain ⟨t0, t1⟩ := ih
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩ := eng1 n
  refine ⟨?_, ?_⟩
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_def]; dsimp (config := {zeta := false}) only; repeat' r2_step
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_def]; dsimp (config := {zeta := false}) only; repeat' r2_step

theorem eng2 (n : Nat) : Eng2 n := by
  induction n with
  | zero => exact eng2_zero
  | succ n ih => exact eng2_succ n ih


/-! ## The neighbour-updater is idle again after a top-level call -/

def idle (s : St) : Prop := s.upStack = [] ∧ s.upAdded = [] ∧ s.upCount = 0

/-- oos and the updater fields are unchanged. -/
def Uq (s s' : St) : Prop := s'.oos = s.oos ∧ s'.upStack = s.upStack ∧ s'.upAdded = s.upAdded ∧ s'.upCount = s.upCount

theorem uq_refl (s : St) : Uq s s := ⟨rfl, rfl, rfl, rfl⟩
theorem uq_trans (a b c : St) : Uq a b → Uq b c → Uq a c := by
  rintro ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩; exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4⟩

theorem uq_beSet (id f) : Pres Uq (beSet id f) := fun _ => uq_refl _
theorem uq_removeTicker (p) : Pres Uq (removeTicker p) := by
  intro s; unfold removeTicker; show Uq s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

macro "up_step" : tactic => `(tactic| first
  | with_reducible exact pres_getS ⟨uq_refl, uq_trans⟩ _
  | with_reducible exact uq_beSet _ _
  | with_reducible exact uq_removeTicker _
  | with_reducible exact pres_beOf ⟨uq_refl, uq_trans⟩ _
  | with_reducible exact pres_pure uq_refl _
  | with_reducible exact pres_get uq_refl
  | (refine pres_modify (fun s => ?_); first | exact ⟨rfl, rfl, rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl, rfl, rfl⟩))
  | with_reducible refine pres_bind uq_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible assumption
  | dsimp only
  | split)

theorem uq_getBE (p) : Pres Uq (getBE p) := by
  unfold getBE; repeat' up_step
theorem uq_removeBlockEntity (p) : Pres Uq (removeBlockEntity p) := by
  unfold removeBlockEntity; repeat' up_step
theorem uq_updateTicker (id) : Pres Uq (updateTicker id) := by
  unfold updateTicker; repeat' up_step
theorem uq_setBlockEntity (id) : Pres Uq (setBlockEntity id) := by
  have := uq_updateTicker id
  unfold setBlockEntity; repeat' up_step

def RQ (s s' : St) : Prop := Frame s s' ∧ (idle s → s'.oos = none → idle s')

theorem rq_refl (s : St) : RQ s s := ⟨frame_of_q (q_refl s), fun h _ => h⟩
theorem rq_trans (a b c : St) : RQ a b → RQ b c → RQ a c := by
  rintro ⟨f1, h1⟩ ⟨f2, h2⟩
  refine ⟨frame_trans f1 f2, fun hi ho => ?_⟩
  have hb : b.oos = none := by
    cases hb : b.oos with
    | none => rfl
    | some x => exact absurd (f2.2.2 (by simp [hb])) (by simp [ho])
  exact h2 (h1 hi hb) ho

theorem pres_rq {α} {m : M α} (hF : Pres Frame m) (hU : Pres Uq m) : Pres RQ m :=
  fun s => ⟨hF s, fun hi _ => by
    obtain ⟨_, a, b, c⟩ := hU s
    exact ⟨a.trans hi.1, b.trans hi.2.1, c.trans hi.2.2⟩⟩


theorem outOfFuel_oos {α} [Inhabited α] (s : St) : ((outOfFuel : M α).run s).2.oos.isSome = true := by
  unfold outOfFuel setOos
  show (if (s.oos.isNone) = true then _ else s).oos.isSome = true
  split
  · simp
  · rename_i h; cases hh : s.oos <;> simp_all

theorem ru_succ_run (n : Nat) (s : St) : (runUpdates (n+1)).run s =
    (if (s.upStack.isEmpty && s.upAdded.isEmpty) = true then
      ((), { s with upStack := [], upAdded := [], upCount := 0 })
    else (runUpdates n).run ((innerRun n).run { s with upStack := s.upAdded ++ s.upStack, upAdded := [] }).2) := by
  rw [runUpdates.eq_2, bind_run]
  show StateT.run (ite ((s.upStack.isEmpty && s.upAdded.isEmpty) = true) _ _) s = _
  by_cases c : (s.upStack.isEmpty && s.upAdded.isEmpty) = true
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl

theorem ru_idle (n : Nat) : ∀ (s : St), ((runUpdates n).run s).2.oos = none → idle ((runUpdates n).run s).2 := by
  induction n with
  | zero => intro s h; rw [runUpdates.eq_1] at h; have := outOfFuel_oos (α := Unit) s; rw [h] at this; simp at this
  | succ n ih =>
    intro s h
    rw [ru_succ_run] at h ⊢
    by_cases c : (s.upStack.isEmpty && s.upAdded.isEmpty) = true
    · rw [if_pos c]; exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg c] at h ⊢; exact ih _ h

theorem addAndRun_idle (n : Nat) (u : Upd) (s : St) (h0 : s.upCount = 0) :
    ((addAndRun (n+1) u).run s).2 =
      ((runUpdates n).run { s with upCount := s.upCount + 1, upStack := u :: s.upStack }).2 := by
  rw [addAndRun.eq_2]
  msimp [h0]

theorem innerRun_idle (n : Nat) (s : St) (h : s.upStack = []) : (innerRun (n+1)).run s = ((), s) := by
  rw [innerRun.eq_2]
  msimp [h]

theorem rq_getS (p : Pos) : Pres RQ (getS p) := fun s => rq_refl s
theorem rq_beOf (id : Nat) : Pres RQ (beOf id) := fun s => rq_refl s

theorem rq_setOos (r : String) : Pres RQ (setOos r) := by
  intro s
  refine ⟨frame_setOos r s, fun hi ho => ?_⟩
  unfold setOos at ho ⊢
  revert ho
  show (if s.oos.isNone then _ else s).oos = none → idle (if s.oos.isNone then _ else s)
  split
  · intro ho; exact absurd ho (by simp)
  · intro _; exact hi

theorem rq_outOfFuel {α} [Inhabited α] : Pres RQ (outOfFuel : M α) :=
  pres_bind rq_trans (rq_setOos _) (fun _ => pres_pure rq_refl _)

theorem rq_writeCell (a b c d) : Pres RQ (writeCell a b c d) :=
  pres_rq (frameTickOK.toPrimOK.writeCell _ _ _ _) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
theorem rq_scheduleTick (a b c) : Pres RQ (scheduleTick a b c) :=
  pres_rq (frameTickOK.toPrimOK.scheduleTick _ _ _) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
theorem rq_blockEvent (a) : Pres RQ (blockEvent a) :=
  pres_rq (frameTickOK.toPrimOK.blockEvent _) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
theorem rq_beSet (a b) : Pres RQ (beSet a b) := pres_rq (frameTickOK.toPrimOK.beSet _ _) (uq_beSet _ _)
theorem rq_newBE (a b c d e f) : Pres RQ (newBE a b c d e f) :=
  pres_rq (frameTickOK.toPrimOK.newBE _ _ _ _ _ _) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
theorem rq_setBlockEntity (a) : Pres RQ (setBlockEntity a) :=
  pres_rq (frameTickOK.toPrimOK.setBlockEntity _) (uq_setBlockEntity _)
theorem rq_removeBlockEntity (a) : Pres RQ (removeBlockEntity a) :=
  pres_rq (frameTickOK.toPrimOK.removeBlockEntity _) (uq_removeBlockEntity _)
theorem rq_getBE (a) : Pres RQ (getBE a) := pres_rq (frameTickOK.toPrimOK.getBE _) (uq_getBE _)
theorem rq_updateTicker (a) : Pres RQ (updateTicker a) :=
  pres_rq (frameTickOK.toPrimOK.updateTicker _) (uq_updateTicker _)

set_option hygiene false in
macro "rq_basic" : tactic => `(tactic| first
  | with_reducible exact rq_getS _
  | with_reducible exact rq_beOf _
  | with_reducible exact rq_setOos _
  | with_reducible exact rq_writeCell _ _ _ _
  | with_reducible exact rq_scheduleTick _ _ _
  | with_reducible exact rq_blockEvent _
  | with_reducible exact rq_beSet _ _
  | with_reducible exact rq_newBE _ _ _ _ _ _
  | with_reducible exact rq_setBlockEntity _
  | with_reducible exact rq_removeBlockEntity _
  | with_reducible exact rq_getBE _
  | with_reducible exact rq_updateTicker _
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rq_refl _
  | with_reducible exact pres_get rq_refl
  | with_reducible refine pres_bind rq_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rq_refl rq_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rq_refl rq_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rq_refl rq_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); exact ⟨frame_of_q ⟨rfl, rfl, rfl, rfl⟩, fun hi _ => hi⟩)
  | dsimp only
  | split)

theorem rq_playNote (st p) : Pres RQ (playNote st p) := by
  unfold playNote
  repeat' rq_basic

theorem rq_updateShape (st p d np ns) : Pres RQ (updateShape st p d np ns) := by
  unfold updateShape
  repeat' rq_basic

theorem rq_updateFromNeighbourShapes (st p) : Pres RQ (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rq_refl rq_trans _ _ (fun _ _ =>
    pres_bind rq_trans (pres_bind rq_trans (pres_get rq_refl) (fun _ => pres_pure rq_refl _))
      (fun _ => rq_updateShape _ _ _ _ _))

def EngQ (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RQ (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RQ (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RQ (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RQ (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RQ (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RQ (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RQ (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RQ (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RQ (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RQ (addAndRun n a0)) ∧
    (Pres RQ (runUpdates n)) ∧
    (Pres RQ (innerRun n)) ∧
    (∀ a0, Pres RQ (runNext n a0)) ∧
    (∀ a0 a1, Pres RQ (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RQ (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RQ (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RQ (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RQ (beFinalTick n a0)) ∧
    (∀ a0, Pres RQ (beTick n a0)) ∧
    (∀ a0 a1, Pres RQ (blockTick n a0 a1))

theorem engQ_zero : EngQ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rq_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rq_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rq_outOfFuel
  · rw [runUpdates.eq_1]; exact rq_outOfFuel
  · rw [innerRun.eq_1]; exact rq_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rq_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rq_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rq_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rq_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rq_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rq_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rq_outOfFuel

set_option hygiene false in
macro "rq_step" : tactic => `(tactic| first
  | with_reducible exact rq_playNote _ _
  | with_reducible exact rq_updateFromNeighbourShapes _ _
  | with_reducible exact rq_updateShape _ _ _ _ _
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
  | rq_basic)

set_option maxHeartbeats 4000000 in
theorem engQ_succ (n : Nat) (ih : EngQ n) : EngQ (n+1) := by
  have hF := engP frameTickOK.toPrimOK (n+1)
  obtain ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19⟩ := hF
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2 a3; rw [chunkSet.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2 a3; rw [onPlace.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2; rw [affectRemoval.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2; rw [destroyBlock.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1; rw [updateNeighborsAt.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro u s
    refine ⟨F9 u s, fun hi ho => ?_⟩
    rw [addAndRun_idle n u s hi.2.2] at ho ⊢
    exact ru_idle n _ ho
  · intro s
    exact ⟨F10 s, fun _ ho => ru_idle (n+1) s ho⟩
  · intro s
    refine ⟨F11 s, fun hi ho => ?_⟩
    have := innerRun_idle n s hi.1
    show idle ((innerRun (n+1)).run s).2
    rw [this]; exact hi
  · intro a0; rw [runNext.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1; rw [updateNeighborsInFront.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1; rw [checkIfExtend.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0; rw [beFinalTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0; rw [beTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step
  · intro a0 a1; rw [blockTick.eq_def]; dsimp (config := {zeta := false}) only; repeat' rq_step

theorem engQ (n : Nat) : EngQ n := by
  induction n with
  | zero => exact engQ_zero
  | succ n ih => exact engQ_succ n ih


/-! ## Phases -/

def RI (s s' : St) : Prop := R1 s s' ∧ RQ s s'
theorem ri_refl (s : St) : RI s s := ⟨r1_refl s, rq_refl s⟩
theorem ri_trans (a b c : St) : RI a b → RI b c → RI a c := fun h k => ⟨r1_trans _ _ _ h.1 k.1, rq_trans _ _ _ h.2 k.2⟩
theorem pres_and {α} {m : M α} (h1 : Pres R1 m) (h2 : Pres RQ m) : Pres RI m := fun s => ⟨h1 s, h2 s⟩

def RJ (s s' : St) : Prop := R2 s s' ∧ RQ s s'
theorem rj_refl (s : St) : RJ s s := ⟨r2_refl s, rq_refl s⟩
theorem rj_trans (a b c : St) : RJ a b → RJ b c → RJ a c := fun h k => ⟨r2_trans _ _ _ h.1 k.1, rq_trans _ _ _ h.2 k.2⟩
theorem pres_and2 {α} {m : M α} (h1 : Pres R2 m) (h2 : Pres RQ m) : Pres RJ m := fun s => ⟨h1 s, h2 s⟩

theorem ri_modify {f : St → St} (h : ∀ s, SameAll s (f s) ∧ (f s).oos = s.oos ∧ (f s).world = s.world ∧ (f s).log = s.log ∧
    (f s).handling = s.handling ∧ (f s).upStack = s.upStack ∧ (f s).upAdded = s.upAdded ∧ (f s).upCount = s.upCount) :
    Pres RI (modify f) := by
  intro s
  obtain ⟨a, b, c, d, e, f1, f2, f3⟩ := h s
  refine ⟨R1.of_same a, frame_of_q ⟨c, d, b, e⟩, fun hi _ => ⟨?_, ?_, ?_⟩⟩
  · exact f1.trans hi.1
  · exact f2.trans hi.2.1
  · exact f3.trans hi.2.2

set_option hygiene false in
macro "ri_step" : tactic => `(tactic| first
  | with_reducible exact hb _ _
  | with_reducible exact pres_and (r1_setOos _) (rq_setOos _)
  | with_reducible exact pres_get ri_refl
  | with_reducible exact pres_pure ri_refl _
  | with_reducible refine pres_bind ri_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_forIn_list ri_refl ri_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_discard ?_
  | (refine ri_modify (fun s => ?_); exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | dsimp only
  | split)

theorem ph1_pres (n : Nat) : Pres RI (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RI (blockTick n a0 a1) := fun a0 a1 =>
    pres_and ((eng1 n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1) ((engQ n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1)
  unfold blockTicksPhase
  repeat' ri_step


theorem rj_modify {f : St → St} (h : ∀ s, SameAll s (f s) ∧ (f s).oos = s.oos ∧ (f s).world = s.world ∧ (f s).log = s.log ∧
    (f s).handling = s.handling ∧ (f s).upStack = s.upStack ∧ (f s).upAdded = s.upAdded ∧ (f s).upCount = s.upCount) :
    Pres RJ (modify f) := by
  intro s
  obtain ⟨a, b, c, d, e, f1, f2, f3⟩ := h s
  refine ⟨(R1.of_same a).toR2, frame_of_q ⟨c, d, b, e⟩, fun hi _ => ⟨?_, ?_, ?_⟩⟩
  · exact f1.trans hi.1
  · exact f2.trans hi.2.1
  · exact f3.trans hi.2.2

set_option hygiene false in
macro "rj_step" : tactic => `(tactic| first
  | with_reducible exact hT _ _ _ _
  | with_reducible exact ih
  | with_reducible exact pres_and2 (presR2 (r1_setOos _)) (rq_setOos _)
  | with_reducible exact pres_and2 (presR2 (r1_getS _)) (rq_getS _)
  | with_reducible exact pres_get rj_refl
  | with_reducible exact pres_pure rj_refl _
  | with_reducible refine pres_bind rj_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_discard ?_
  | (refine rj_modify (fun s => ?_); exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | dsimp only
  | split)

theorem ph2_pres (n : Nat) : Pres RJ (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact pres_and2 (presR2 (r1_setOos _)) (rq_setOos _)
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RJ (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      pres_and2 ((eng2 k).1 a0 a1 a2 a3) ((engQ k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3)
    rw [runBlockEvents.eq_2]
    repeat' rj_step


def tbody (n : Nat) (w : Nat) (kept : List Nat) : M (ForInStep (List Nat)) := do
  let s ← get
  match s.wr[w]! with
  | none => pure (ForInStep.yield kept)
  | some id =>
    if s.bes[id]!.removed = true then pure (ForInStep.yield kept)
    else do
      boundTick n id
      pure (ForInStep.yield (kept ++ [w]))

theorem tbe_eq (n : Nat) : tickBlockEntities n =
    (modify (fun s => { s with tickingBE := true, tickers := s.tickers ++ s.pendingT, pendingT := [] }) >>= fun _ =>
      get >>= fun s1 => forIn s1.tickers ([] : List Nat) (tbody n) >>= fun kept =>
        modify fun s => { s with tickers := kept, tickingBE := false }) := rfl

theorem ri_boundTick (n : Nat) (id : Nat) : Pres RI (boundTick n id) := by
  have hb : ∀ a0, Pres RI (beTick n a0) := fun a0 =>
    pres_and ((eng1 n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0) ((engQ n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0)
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | ri_step)

theorem pres_tbody (n w kept) : Pres RI (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact ri_boundTick n _ | ri_step)

theorem loop_val (n : Nat) (list : List Nat) : ∀ (kept0 : List Nat) (s : St),
    ∃ l', ((forIn list kept0 (tbody n)).run s).1 = kept0 ++ l' ∧ l'.Sublist list := by
  induction list with
  | nil => intro k s; exact ⟨[], by simp [forIn, List.forIn_nil]; rfl, List.Sublist.slnil⟩
  | cons w l ih =>
    intro k s
    rw [List.forIn_cons, bind_run]
    have hv : ∃ k', ((tbody n w k).run s).1 = ForInStep.yield k' ∧ (k' = k ∨ k' = k ++ [w]) := by
      unfold tbody
      rw [bind_run]
      show ∃ k', (((fun s : St => match s.wr[w]! with
        | none => pure (ForInStep.yield k)
        | some id => if s.bes[id]!.removed = true then pure (ForInStep.yield k)
          else (boundTick n id >>= fun _ => pure (ForInStep.yield (k ++ [w])))) s).run s).1 = ForInStep.yield k' ∧ _
      rcases h : s.wr[w]! with _ | id
      · simp only [h]; exact ⟨k, rfl, Or.inl rfl⟩
      · simp only [h]
        by_cases hr : s.bes[id]!.removed = true
        · simp only [hr, if_true]; exact ⟨k, rfl, Or.inl rfl⟩
        · simp only [hr, if_false]
          exact ⟨k ++ [w], rfl, Or.inr rfl⟩
    obtain ⟨k', hk', hk''⟩ := hv
    rw [hk']
    obtain ⟨l', e1, e2⟩ := ih k' ((tbody n w k).run s).2
    rcases hk'' with h | h
    · exact ⟨l', by rw [e1, h], e2.cons _⟩
    · exact ⟨w :: l', by rw [e1, h]; simp, e2.cons₂ _⟩


structure Inv' (s : St) : Prop where
  J : J s
  idle : idle s
  ticking : s.tickingBE = false
  pend : s.pendingT = []

theorem inv'_ph1 (n : Nat) (s : St) (h : Inv' s) (ho : (ph1 n s).oos = none) : Inv' (ph1 n s) := by
  obtain ⟨r1, rq⟩ := ph1_pres n s
  obtain ⟨a, b, c, d⟩ := r1 h.J
  exact ⟨c, rq.2 h.idle ho, a.trans h.ticking, d.trans h.pend⟩

theorem inv'_ph2 (n : Nat) (s : St) (h : Inv' s) (ho : (ph2 n s).oos = none) : Inv' (ph2 n s) := by
  obtain ⟨r1, rq⟩ := ph2_pres n s
  obtain ⟨a, b, c, d⟩ := r1 h.ticking h.J
  exact ⟨c, rq.2 h.idle ho, a.trans h.ticking, d.trans h.pend⟩

theorem inv'_ph3 (n : Nat) (s : St) (h : Inv' s) (ho : (ph3 n s).oos = none) : Inv' (ph3 n s) := by
  obtain ⟨s1, hs1⟩ : ∃ s1 : St, s1 = { s with tickingBE := true, tickers := s.tickers ++ s.pendingT, pendingT := [] } :=
    ⟨_, rfl⟩
  have e : ph3 n s = { ((forIn s1.tickers ([] : List Nat) (tbody n)).run s1).2 with
      tickers := ((forIn s1.tickers ([] : List Nat) (tbody n)).run s1).1, tickingBE := false } := by
    unfold ph3; rw [tbe_eq]; rw [hs1]; rfl
  rw [e] at ho ⊢
  generalize hL : (forIn s1.tickers ([] : List Nat) (tbody n)).run s1 = L at ho ⊢
  have hlist : s1.tickers = s.tickers := by rw [hs1]; simp [h.pend]
  have hJ1 : J s1 := by
    refine J_of_same ?_ h.J
    rw [hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [h.pend]⟩
  have hid1 : idle s1 := by rw [hs1]; exact h.idle
  have hpl := pres_forIn_list ri_refl ri_trans s1.tickers ([] : List Nat) (f := tbody n) (fun w k => pres_tbody n w k) s1
  rw [hL] at hpl
  obtain ⟨a1, rq⟩ := hpl
  have hJL := (a1 hJ1).2.2.1
  have hvl := loop_val n s1.tickers [] s1
  rw [hL] at hvl
  obtain ⟨l', hk, hsub⟩ := hvl
  have hnd : L.1.Nodup := by
    rw [hk]; simpa using hsub.nodup (by rw [hlist]; exact h.J.tNodup)
  have hlt : ∀ w ∈ L.1, w < L.2.wr.size := by
    intro w hw
    rw [hk] at hw; simp at hw
    have := hsub.subset hw
    have h2 := hJ1.tLt w this
    have := (a1 hJ1).2.1
    omega
  refine ⟨?_, ?_, rfl, ?_⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, _, _⟩ := hJL
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, hnd, hlt⟩
  · have := rq.2 hid1 ho
    exact this
  · exact ((a1 hJ1).2.2.2).trans (by rw [hs1])


/-- per-event preservation (for P2): one `triggerEvent` call preserves `Inv'` (when no fuel runs out). -/
theorem trigger_inv' (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) (h : Inv' s)
    (ho : ((triggerEvent k st p b0 b1).run s).2.oos = none) : Inv' ((triggerEvent k st p b0 b1).run s).2 := by
  have hT := pres_and2 ((eng2 k).1 st p b0 b1) ((engQ k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1) s
  obtain ⟨r1, rq⟩ := hT
  obtain ⟨a, b, c, d⟩ := r1 h.ticking h.J
  exact ⟨c, rq.2 h.idle ho, a.trans h.ticking, d.trans h.pend⟩

/-- `Inv'` gives the old `Inv` fields (all but `movedOK`). -/
theorem Inv'.mapLive {s : St} (h : Inv' s) : ∀ p id, s.beMap p = some id → s.bes[id]!.removed = false →
    s.bes[id]!.pos = p ∧ (s.world p).isMoving = true ∧ s.bes[id]!.progress ≤ 2 ∧
    s.bes[id]!.progressO ≤ s.bes[id]!.progress := fun p id hm hr => by
  have hlt := h.J.mapSize p id hm
  exact ⟨h.J.mapPos p id hm, h.J.mapMov p id hm hr, (h.J.prog id hlt).1, (h.J.prog id hlt).2⟩

theorem Inv'.tickOnce {s : St} (h : Inv' s) : s.tickers.Nodup ∧ ∀ w₁ ∈ s.tickers, ∀ w₂ ∈ s.tickers, ∀ id,
    s.wr[w₁]! = some id → s.wr[w₂]! = some id → s.bes[id]!.removed = false → w₁ = w₂ := by
  refine ⟨h.J.tNodup, fun w₁ _ w₂ _ id h1 h2 _ => ?_⟩
  have a := (h.J.wrTA w₁ id h1).2
  have b := (h.J.wrTA w₂ id h2).2
  rw [a] at b; exact Option.some.inj b

/-- states with no block entities at all (e.g. `St.ofList`) satisfy `Inv'`. -/
theorem inv'_of_empty {s : St} (hb : s.bes = #[]) (hm : ∀ p, s.beMap p = none) (hw : s.wr = #[])
    (ht : ∀ p, s.tickerAt p = none) (htk : s.tickers = []) (hp : s.pendingT = [])
    (hu : s.upStack = [] ∧ s.upAdded = [] ∧ s.upCount = 0) (hk : s.tickingBE = false) : Inv' s := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hu, hk, hp⟩
  · intro p id h; rw [hm] at h; cases h
  · intro p id h; rw [hm] at h; cases h
  · intro p id h; rw [hm] at h; cases h
  · intro id h; rw [hb] at h; simp at h
  · intro id h; rw [hb] at h; simp at h
  · intro id h; rw [hb] at h; simp at h
  · intro w id h; rw [hw] at h; simp at h
  · intro p id h; rw [hm] at h; cases h
  · rw [htk]; exact List.nodup_nil
  · intro w h; rw [htk] at h; cases h


/-! ## movedOK: no block entity carries a moving_piston -/

def mvOK (s : St) : Prop := ∀ id : Nat, id < s.bes.size → ((s.bes[id]! : BE).moved).isMoving = false
def RM (s s' : St) : Prop := mvOK s → mvOK s'

theorem rm_refl (s : St) : RM s s := fun h => h
theorem rm_trans (a b c : St) : RM a b → RM b c → RM a c := fun h k hm => k (h hm)

theorem rm_same {s s' : St} (h : s'.bes = s.bes) : RM s s' := by
  intro hm id hid; rw [h]; rw [h] at hid; exact hm id hid

theorem rm_beSet (id : Nat) (f : BE → BE) (hf : ∀ b, (f b).moved = b.moved) : Pres RM (beSet id f) := by
  intro s hm j hj
  have e : ((beSet id f).run s).2 = { s with bes := s.bes.modify id f } := by msimp [beSet]
  rw [e] at hj ⊢
  simp only [Array.size_modify] at hj
  rcases modify_cases s.bes id j f with h | ⟨_, h⟩
  · show ((s.bes.modify id f)[j]! : BE).moved.isMoving = false
    rw [h]; exact hm j hj
  · show ((s.bes.modify id f)[j]! : BE).moved.isMoving = false
    rw [h, hf]; exact hm j hj

theorem rm_newBE (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (hmv : m.isMoving = false) :
    Pres RM (newBE p c m d e sc) := by
  intro s hm j hj
  have e1 : ((newBE p c m d e sc).run s).2 = { s with bes := s.bes.push (nbe p c m d e sc), log := Change.newBE s.bes.size :: s.log } := by
    rw [show ((newBE p c m d e sc).run s).2 = ((newBE p c m d e sc).run s).2 from rfl, newBE_run]
  rw [e1] at hj ⊢
  show ((s.bes.push (nbe p c m d e sc))[j]! : BE).moved.isMoving = false
  simp only [Array.size_push] at hj
  by_cases h : j < s.bes.size
  · rw [bes_push_get _ _ _ h]; exact hm j h
  · have : j = s.bes.size := by omega
    subst this; rw [bes_push_last]; exact hmv

theorem rm_getS (p : Pos) : Pres RM (getS p) := fun s => rm_refl s
theorem rm_beOf (id : Nat) : Pres RM (beOf id) := fun s => rm_refl s

theorem rm_setOos (r : String) : Pres RM (setOos r) := by
  intro s; unfold setOos; show RM s (if s.oos.isNone then _ else s)
  split
  · exact rm_same rfl
  · exact rm_refl s

theorem rm_scheduleTick (a b c) : Pres RM (scheduleTick a b c) := fun s => rm_same rfl
theorem rm_blockEvent (a) : Pres RM (blockEvent a) := fun s => rm_same rfl
theorem rm_writeCell (a b c d) : Pres RM (writeCell a b c d) := fun s => rm_same rfl

set_option hygiene false in
macro "mv_step" : tactic => `(tactic| first
  | with_reducible exact rm_getS _
  | with_reducible exact rm_beOf _
  | with_reducible exact rm_setOos _
  | with_reducible exact rm_beSet _ _ (fun _ => rfl)
  | with_reducible exact PresK.app ‹PresK _ _› _
  | with_reducible exact pres_pure rm_refl _
  | with_reducible exact pres_get rm_refl
  | with_reducible refine pres_bind rm_trans ?_ (fun _ => ?_)
  | with_reducible refine pres_ite ?_ ?_
  | (pres_is_have; with_reducible refine pres_have (fun _ => ?_) (fun _ _ => ?_))
  | with_reducible refine pres_map _ ?_
  | with_reducible refine pres_discard ?_
  | with_reducible refine pres_forIn_list rm_refl rm_trans _ _ (fun _ _ => ?_)
  | with_reducible refine pres_forM_list rm_refl rm_trans _ (fun _ => ?_)
  | with_reducible refine pres_foldlM_list rm_refl rm_trans _ _ (fun _ _ => ?_)
  | (refine pres_modify (fun s => ?_); first | exact rm_same rfl | (split <;> exact rm_same rfl))
  | dsimp only
  | split)

theorem rm_getBE (p) : Pres RM (getBE p) := by
  unfold getBE; repeat' mv_step
theorem rm_removeTicker (p) : Pres RM (removeTicker p) := by
  intro s; unfold removeTicker; show RM s (match s.tickerAt p with | none => s | some w => _)
  split <;> exact rm_same rfl
theorem rm_removeBlockEntity (p) : Pres RM (removeBlockEntity p) := by
  have := rm_removeTicker p
  unfold removeBlockEntity
  repeat' (first | with_reducible exact this | mv_step)
theorem rm_updateTicker (id) : Pres RM (updateTicker id) := by
  have := rm_removeTicker
  unfold updateTicker
  repeat' (first | with_reducible exact this _ | mv_step)
theorem rm_setBlockEntity (id) : Pres RM (setBlockEntity id) := by
  have := rm_updateTicker id
  unfold setBlockEntity
  repeat' (first | with_reducible exact this | mv_step)

end UM.Speed
