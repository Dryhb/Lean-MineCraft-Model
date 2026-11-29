import UM.Speed.P2Split
import UM.Speed.P2Acq

namespace UM.Speed
open UM

theorem avComp : AVcomp := by
  intro S1 G1 S2 G2 Va Vm Vb h1 h2 hm u L hu hn hLa hLb
  have hLm : ∀ p, Vm.world p ≠ .air → p ∈ L := by
    intro p hp
    rcases hm p hp with h | h
    · exact hLa p h
    · exact hLb p h
  obtain ⟨x1, y1⟩ := h1 u L hu hn hLa hLm
  obtain ⟨x2, y2⟩ := h2 u L hu hn hLm hLb
  refine ⟨Nat.le_trans x2 x1, fun he => ?_⟩
  have e1 : cnt L Vm = cnt L Va := Nat.le_antisymm x1 (he ▸ x2)
  obtain ⟨p1, q1⟩ := y1 e1
  obtain ⟨p2, q2⟩ := y2 (he.trans e1.symm)
  constructor <;> omega

/-! ## One `setBlock`-free block-entity installation -/

set_option hygiene false in
macro "msimp'" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [$l,*, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, beSet])

theorem sh_bes_modify_get (a : Array BE) (i j : Nat) (f : BE → BE) :
    (a.modify i f)[j]! = if i = j ∧ i < a.size then f a[j]! else a[j]! := by
  by_cases h : j < a.size
  · by_cases hi : i = j
    · subst hi; simp [Array.modify, Array.modifyM, getElem!_pos, h]
    · simp [Array.modify, Array.modifyM, hi, getElem!_pos, h]
      split <;> simp [getElem!_pos, Array.getElem_set, hi, h]
  · have h2 : ¬ j < (a.modify i f).size := by simpa using h
    simp [getElem!_neg, h]
    intro h1 h2; omega

theorem sh_bes_push_get (a : Array BE) (b : BE) (j : Nat) (h : j < a.size) : (a.push b)[j]! = a[j]! := by
  simp [getElem!_pos, h, Array.getElem_push, Nat.lt_succ_of_lt h]

theorem sh_bes_push_last (a : Array BE) (b : BE) : (a.push b)[a.size]! = b := by
  simp [getElem!_pos]

def nbe' (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) : BE :=
  { pos := p, cached := c, moved := m, dir := d, extending := e, source := sc }

theorem sh_newBE_run (p : Pos) (c m : BS) (d : Dir) (e sc : Bool) (s : St) :
    (newBE p c m d e sc).run s =
      (s.bes.size, { s with bes := s.bes.push (nbe' p c m d e sc), log := .newBE s.bes.size :: s.log }) := by
  msimp' [newBE, nbe']

theorem sh_ut_some (id : Nat) (s : St) (a f) (hc : s.bes[id]!.cached = .moving a f) (w : Nat)
    (hw : s.tickerAt s.bes[id]!.pos = some w) :
    ((updateTicker id).run s).2 = { s with wr := s.wr.set! w (some id) } := by
  msimp' [updateTicker, hc, hw]

theorem sh_ut_none (id : Nat) (s : St) (a f) (hc : s.bes[id]!.cached = .moving a f)
    (hw : s.tickerAt s.bes[id]!.pos = none) :
    ((updateTicker id).run s).2 =
      { s with wr := s.wr.push (some id), tickerAt := updFun s.tickerAt s.bes[id]!.pos (some s.wr.size),
               tickers := if s.tickingBE then s.tickers else s.tickers ++ [s.wr.size],
               pendingT := if s.tickingBE then s.pendingT ++ [s.wr.size] else s.pendingT } := by
  msimp' [updateTicker, hc, hw]

theorem sh_ut_fields (id : Nat) (s : St) (a f) (hc : s.bes[id]!.cached = .moving a f) :
    ((updateTicker id).run s).2.world = s.world ∧ ((updateTicker id).run s).2.beMap = s.beMap ∧
    ((updateTicker id).run s).2.bes = s.bes := by
  cases hw : s.tickerAt s.bes[id]!.pos
  · rw [sh_ut_none id s a f hc hw]; exact ⟨rfl, rfl, rfl⟩
  · rename_i w; rw [sh_ut_some id s a f hc w hw]; exact ⟨rfl, rfl, rfl⟩

theorem sh_sbe_none (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = true)
    (hp : s.beMap s.bes[id]!.pos = none) :
    ((setBlockEntity id).run s).2 = ((updateTicker id).run { s with
      bes := s.bes.modify id (fun b => { b with cached := s.world s.bes[id]!.pos, hasLevel := true, removed := false }),
      beMap := updFun s.beMap s.bes[id]!.pos (some id) }).2 := by
  msimp' [setBlockEntity, St.get, h, hp]

theorem sh_sbe_some (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = true)
    (j : Nat) (hp : s.beMap s.bes[id]!.pos = some j) (hj : j ≠ id) :
    ((setBlockEntity id).run s).2 = ((updateTicker id).run { s with
      bes := (s.bes.modify id (fun b => { b with cached := s.world s.bes[id]!.pos, hasLevel := true, removed := false })).modify j
               (fun b => { b with removed := true }),
      beMap := updFun s.beMap s.bes[id]!.pos (some id) }).2 := by
  msimp' [setBlockEntity, St.get, h, hp, hj]

/-- the block-entity maps are sane: every mapped id is in range, every live mapped entry sits at its key. -/
def BeOK (s : St) : Prop :=
  (∀ p id, s.beMap p = some id → id < s.bes.size) ∧
  (∀ p id, s.beMap p = some id → s.bes[id]!.removed = false → s.bes[id]!.pos = p)

/-- the cell write and the block-entity installation of one pushed block / head. -/
def addBE (d : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool) : M Unit := do
  modify fun s => wr s d cached
  let id ← newBE d cached moved dir ext src
  setBlockEntity id

def newB (d : Pos) (a : Bool) (f : Dir) (moved : BS) (dir : Dir) (ext src : Bool) : BE :=
  { nbe' d (.moving a f) moved dir ext src with hasLevel := true }

theorem addBE_spec (d : Pos) (a : Bool) (f : Dir) (moved : BS) (dir : Dir) (ext src : Bool) (s : St)
    (hok : BeOK s) :
    let s' := ((addBE d (.moving a f) moved dir ext src).run s).2
    s'.world = updFun s.world d (.moving a f) ∧ s'.beMap = updFun s.beMap d (some s.bes.size) ∧
    s'.bes.size = s.bes.size + 1 ∧ s'.bes[s.bes.size]! = newB d a f moved dir ext src ∧
    ∀ i, i < s.bes.size → s'.bes[i]! =
      (if s.beMap d = some i then { s.bes[i]! with removed := true } else s.bes[i]!) := by
  intro s'
  have e1 : (addBE d (.moving a f) moved dir ext src).run s =
      (setBlockEntity ((newBE d (.moving a f) moved dir ext src).run (wr s d (.moving a f))).1).run
        ((newBE d (.moving a f) moved dir ext src).run (wr s d (.moving a f))).2 := rfl
  rw [sh_newBE_run] at e1
  obtain ⟨s1, hs1⟩ : ∃ s1 : St, s1 = { s with world := updFun s.world d (.moving a f), bes := s.bes.push (nbe' d (.moving a f) moved dir ext src), log := .newBE s.bes.size :: s.log } := ⟨_, rfl⟩
  have e2 : s' = ((setBlockEntity s.bes.size).run s1).2 := by
    show ((addBE d (.moving a f) moved dir ext src).run s).2 = _
    rw [e1, hs1]; rfl
  have f_world : s1.world = updFun s.world d (.moving a f) := by rw [hs1]
  have f_beMap : s1.beMap = s.beMap := by rw [hs1]
  have f_bes : s1.bes = s.bes.push (nbe' d (.moving a f) moved dir ext src) := by rw [hs1]
  have hpos : s1.bes[s.bes.size]!.pos = d := by rw [f_bes, sh_bes_push_last]; rfl
  have hw : s1.world s1.bes[s.bes.size]!.pos = .moving a f := by rw [hpos, f_world]; simp [updFun]
  have hbe : (s1.world s1.bes[s.bes.size]!.pos).hasBE = true := by rw [hw]; rfl
  have hsz : s.bes.size < (s.bes.push (nbe' d (.moving a f) moved dir ext src)).size := by simp
  have hnew : (s.bes.push (nbe' d (.moving a f) moved dir ext src))[s.bes.size]! = nbe' d (.moving a f) moved dir ext src :=
    sh_bes_push_last _ _
  -- after the install step (before the ticker)
  suffices H : ∃ s2 : St, s2.world = updFun s.world d (.moving a f) ∧ s2.beMap = updFun s.beMap d (some s.bes.size) ∧
      s2.bes.size = s.bes.size + 1 ∧ s2.bes[s.bes.size]! = newB d a f moved dir ext src ∧
      (∀ i, i < s.bes.size → s2.bes[i]! =
        (if s.beMap d = some i then { s.bes[i]! with removed := true } else s.bes[i]!)) ∧
      s' = ((updateTicker s.bes.size).run s2).2 by
    obtain ⟨s2, h1, h2, h3, h4, h5, h6⟩ := H
    have hc : s2.bes[s.bes.size]!.cached = .moving a f := by rw [h4]; rfl
    obtain ⟨u1, u2, u3⟩ := sh_ut_fields s.bes.size s2 a f hc
    rw [h6]
    exact ⟨by rw [u1, h1], by rw [u2, h2], by rw [u3, h3], by rw [u3, h4], fun i hi => by rw [u3, h5 i hi]⟩
  have hpos' : s1.bes[s.bes.size]!.pos = d := hpos
  have hcache : s.bes.size < s.bes.size + 1 := by omega
  cases hp : s1.beMap d with
  | none =>
    have hp' : s1.beMap s1.bes[s.bes.size]!.pos = none := by rw [hpos']; exact hp
    refine ⟨{ s1 with
      bes := s1.bes.modify s.bes.size (fun b => { b with cached := s1.world s1.bes[s.bes.size]!.pos, hasLevel := true, removed := false }),
      beMap := updFun s1.beMap s1.bes[s.bes.size]!.pos (some s.bes.size) }, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f_world]
    · simp [f_beMap, hpos']
    · simp [f_bes]
    · rw [sh_bes_modify_get, if_pos ⟨rfl, by rw [f_bes]; simpa using hsz⟩, f_bes, hnew]
      simp [nbe', newB, f_world, updFun]
    · intro i hi
      simp only [sh_bes_modify_get, f_bes]
      rw [if_neg (by intro h; omega), sh_bes_push_get _ _ _ hi]
      rw [f_beMap] at hp
      rw [if_neg (by intro h; rw [hp] at h; cases h)]
    · rw [e2, sh_sbe_none s1 s.bes.size hbe hp']
  | some j =>
    have hj : j < s.bes.size := by
      rw [f_beMap] at hp; exact hok.1 d j hp
    have hjne : j ≠ s.bes.size := by omega
    have hp' : s1.beMap s1.bes[s.bes.size]!.pos = some j := by rw [hpos']; exact hp
    refine ⟨{ s1 with
      bes := (s1.bes.modify s.bes.size (fun b => { b with cached := s1.world s1.bes[s.bes.size]!.pos, hasLevel := true, removed := false })).modify j
               (fun b => { b with removed := true }),
      beMap := updFun s1.beMap s1.bes[s.bes.size]!.pos (some s.bes.size) }, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f_world]
    · simp [f_beMap, hpos']
    · simp [f_bes]
    · simp only [sh_bes_modify_get, f_bes]
      rw [if_neg (fun h => hjne h.1)]
      simp [hnew, nbe', newB, f_world, updFun]
    · intro i hi
      simp only [sh_bes_modify_get, f_bes]
      rw [f_beMap] at hp
      by_cases hij : j = i
      · subst hij
        rw [if_pos ⟨rfl, by simp; omega⟩, if_neg (by intro h; omega), sh_bes_push_get _ _ _ hi, if_pos hp]
      · rw [if_neg (by intro h; omega), if_neg (by intro h; omega), sh_bes_push_get _ _ _ hi, if_neg (by intro h; rw [hp] at h; cases h; omega)]
    · rw [e2, sh_sbe_some s1 s.bes.size hbe j hp' hjne]

theorem addBE_view (d : Pos) (a : Bool) (f : Dir) (moved : BS) (dir : Dir) (ext src : Bool) (s : St)
    (hok : BeOK s) (s' : St) (hs : ((addBE d (.moving a f) moved dir ext src).run s).2 = s') :
    s'.world = updFun s.world d (.moving a f) ∧ BeOK s' ∧
    s'.beAt d = some (newB d a f moved dir ext src) ∧ ∀ q, q ≠ d → s'.beAt q = s.beAt q := by
  obtain ⟨hw, hm, hsz, hnew, hold⟩ := addBE_spec d a f moved dir ext src s hok
  rw [hs] at hw hm hsz hnew hold
  refine ⟨hw, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p id h
    rw [hm] at h
    rw [hsz]
    by_cases hpd : p = d
    · simp [updFun, hpd] at h; omega
    · simp [updFun, hpd] at h
      have := hok.1 p id h; omega
  · intro p id h hr
    rw [hm] at h
    by_cases hpd : p = d
    · simp [updFun, hpd] at h
      subst h; subst hpd
      rw [hnew]; rfl
    · simp [updFun, hpd] at h
      have hid := hok.1 p id h
      rw [hold id hid] at hr ⊢
      by_cases hd : s.beMap d = some id
      · rw [if_pos hd] at hr; cases hr
      · rw [if_neg hd] at hr ⊢; exact hok.2 p id h hr
  · have : s'.beMap d = some s.bes.size := by rw [hm]; simp [updFun]
    simp only [St.beAt, this, hnew]
    rfl
  · intro q hq
    have hmq : s'.beMap q = s.beMap q := by rw [hm]; simp [updFun, hq]
    simp only [St.beAt, hmq]
    cases h : s.beMap q with
    | none => rfl
    | some i =>
      have hid := hok.1 q i h
      dsimp only
      rw [hold i hid]
      by_cases hd : s.beMap d = some i
      · rw [if_pos hd]
        have : s.bes[i]!.removed = true := by
          cases hr : s.bes[i]!.removed
          · exfalso
            have h1 := hok.2 q i h hr
            have h2 := hok.2 d i hd hr
            exact hq (h1.symm.trans h2)
          · rfl
        simp [this]
      · rw [if_neg hd]

/-! ## The shadow, taken apart -/

def pushBody (dir pd : Dir) (ext : Bool) (x : Pos × BS) (rem : List Pos) : M (ForInStep (List Pos)) :=
  match x with
  | (pos, shape) => do
    let dest := pos.rel pd
    modify fun s => wr s dest (BS.moving false dir)
    let id ← newBE dest (BS.moving false dir) shape dir ext false
    setBlockEntity id
    pure (ForInStep.yield (rem ++ [dest]))

def mbTail (pistonPos : Pos) (dir : Dir) (sticky extending : Bool) (entries : List (Pos × BS))
    (removed : List Pos) : M Bool := do
  let armPos := pistonPos.rel dir
  let __do_jp : Unit → List Pos → M Bool := fun __r removed =>
    match hmIterOrder entries removed with
    | none => pure false
    | some order => do
      forIn order PUnit.unit fun x __s =>
          match x with
          | (pos, snd) => do
            modify fun s => wr s pos BS.air
            pure (ForInStep.yield PUnit.unit)
      pure true
  if extending = true then
      let removed := removed ++ [armPos]
      do
      modify fun s => wr s armPos (BS.moving sticky dir)
      let id ← newBE armPos (BS.moving sticky dir) (BS.head sticky dir false) dir true true
      let __r ← setBlockEntity id
      __do_jp __r removed
    else __do_jp () removed

theorem pushLoop_spec (dir pd : Dir) (ext : Bool) :
    ∀ (l : List (Pos × BS)) (rem : List Pos) (s : St), (l.map Prod.fst).Nodup → BeOK s →
    ∃ s', (forIn l rem (pushBody dir pd ext)).run s = (rem ++ l.map (fun e => e.1.rel pd), s') ∧
      BeOK s' ∧
      (∀ q, (∃ e ∈ l, e.1.rel pd = q) → s'.world q = .moving false dir) ∧
      (∀ q, (∀ e ∈ l, e.1.rel pd ≠ q) → s'.world q = s.world q ∧ s'.beAt q = s.beAt q) ∧
      (∀ e ∈ l, s'.beAt (e.1.rel pd) = some (newB (e.1.rel pd) false dir e.2 dir ext false)) := by
  intro l
  induction l with
  | nil =>
    intro rem s _ hok
    exact ⟨s, by rw [List.map_nil, List.append_nil]; rfl, hok, by simp, by simp, by simp⟩
  | cons e l ih =>
    intro rem s hn hok
    obtain ⟨hne, hnl⟩ := List.nodup_cons.1 hn
    obtain ⟨pos, shape⟩ := e
    obtain ⟨hw1, hok1, hb1, ho1⟩ := addBE_view (pos.rel pd) false dir shape dir ext false s hok _ rfl
    obtain ⟨s', hs', hok', hw', ho', hb'⟩ := ih (rem ++ [pos.rel pd]) _ hnl hok1
    have hrel : ∀ e' ∈ l, e'.1.rel pd ≠ pos.rel pd := by
      intro e' he' h
      have := rel_inj pd h
      exact hne (List.mem_map.2 ⟨e', he', this⟩)
    refine ⟨s', ?_, hok', ?_, ?_, ?_⟩
    · have : (forIn ((pos, shape) :: l) rem (pushBody dir pd ext)).run s =
          (forIn l (rem ++ [pos.rel pd]) (pushBody dir pd ext)).run
            ((addBE (pos.rel pd) (.moving false dir) shape dir ext false).run s).2 := by
        rw [List.forIn_cons]; rfl
      rw [this, hs']
      simp [List.append_assoc]
    · intro q ⟨e', he', hq⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · by_cases h : ∃ e'' ∈ l, e''.1.rel pd = q
        · exact hw' q h
        · have := (ho' q (fun e'' he'' h' => h ⟨e'', he'', h'⟩)).1
          rw [this, hw1, ← hq]; simp [updFun]
      · exact hw' q ⟨e', he', hq⟩
    · intro q hq
      have h0 : q ≠ pos.rel pd := fun h => hq _ (List.mem_cons_self ..) h.symm
      have := ho' q (fun e'' he'' => hq e'' (List.mem_cons_of_mem _ he''))
      refine ⟨this.1.trans ?_, this.2.trans (ho1 q h0)⟩
      rw [hw1]; simp [updFun, h0]
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact ((ho' (pos.rel pd) (fun e'' he'' => hrel e'' he'')).2).trans hb1
      · exact hb' e' he'

theorem zip_range_mem {α} (L : List α) (e : α) (i : Nat) :
    (e, i) ∈ L.zip (List.range L.length) ↔ ∃ h : i < L.length, L[i] = e := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hk2⟩
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hk2
    simp at hk
    obtain ⟨h1, h2⟩ := hk2
    subst h2
    exact ⟨hk, h1⟩
  · rintro ⟨h, he⟩
    refine ⟨i, by simp [h], ?_⟩
    simp [he]

theorem sortByKey_insert_mem {α} (key : α → Nat × Nat) (a : α) (l : List α) (x : α) :
    x ∈ sortByKey.insert key a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [sortByKey.insert]
  | cons b bs ih =>
    unfold sortByKey.insert
    split
    · simp
    · simp [ih]; constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]

theorem sortByKey_mem {α} (key : α → Nat × Nat) (l : List α) (x : α) : x ∈ sortByKey key l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortByKey]
  | cons a as ih => simp [sortByKey, sortByKey_insert_mem, ih]

theorem hmIterOrder_mem {β} (entries : List (Pos × β)) (removed : List Pos) (order : List (Pos × β))
    (h : hmIterOrder entries removed = some order) (e : Pos × β) :
    e ∈ order ↔ e ∈ entries ∧ removed.contains e.1 = false := by
  unfold hmIterOrder at h
  split at h
  · cases h
  · rename_i cap hcap
    simp only [Option.some.injEq] at h
    subst h
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨e', i⟩, hm, rfl⟩
      rw [sortByKey_mem, List.mem_filter, zip_range_mem] at hm
      obtain ⟨⟨hi, he⟩, hr⟩ := hm
      refine ⟨by rw [← he]; exact List.getElem_mem _, ?_⟩
      simpa using hr
    · rintro ⟨hm, hr⟩
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
      refine ⟨(e, i), ?_, rfl⟩
      rw [sortByKey_mem, List.mem_filter, zip_range_mem]
      exact ⟨⟨hi, he⟩, by simpa using hr⟩

def mbJp (entries : List (Pos × BS)) (removed : List Pos) : M Bool :=
  match hmIterOrder entries removed with
  | none => pure false
  | some order => do
    forIn order PUnit.unit fun x __s =>
        match x with
        | (pos, snd) => do
          modify fun s => wr s pos BS.air
          pure (ForInStep.yield PUnit.unit)
    pure true

theorem mbTail_true (p : Pos) (dir : Dir) (sticky : Bool) (entries : List (Pos × BS)) (rem : List Pos) :
    mbTail p dir sticky true entries rem =
      (do addBE (p.rel dir) (.moving sticky dir) (.head sticky dir false) dir true true
          mbJp entries (rem ++ [p.rel dir])) := rfl

theorem mbTail_false (p : Pos) (dir : Dir) (sticky : Bool) (entries : List (Pos × BS)) (rem : List Pos) :
    mbTail p dir sticky false entries rem = mbJp entries rem := rfl

def airBody (x : Pos × BS) (_ : PUnit) : M (ForInStep PUnit) :=
  match x with
  | (pos, _) => do
    modify fun s => wr s pos BS.air
    pure (ForInStep.yield PUnit.unit)

theorem airLoop_spec (order : List (Pos × BS)) (s : St) :
    (forIn order PUnit.unit airBody).run s =
      (PUnit.unit, { s with world := fun q => if q ∈ order.map Prod.fst then .air else s.world q }) := by
  induction order generalizing s with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨pos, sh⟩ := e
    have : (forIn ((pos, sh) :: l) PUnit.unit airBody).run s = (forIn l PUnit.unit airBody).run (wr s pos .air) := by
      rw [List.forIn_cons]; rfl
    rw [this, ih]
    simp only [wr, List.map_cons, List.mem_cons, updFun]
    refine congrArg (fun w : Pos → BS => ((PUnit.unit, { s with world := w }) : PUnit × St)) (funext fun q => ?_)
    by_cases h : q = pos <;> by_cases h2 : q ∈ l.map Prod.fst <;> simp [h, h2]

theorem mbJp_spec (entries : List (Pos × BS)) (removed : List Pos) (s : St) (hres : ((mbJp entries removed).run s).1 = true) :
    ∃ order, hmIterOrder entries removed = some order ∧
      ((mbJp entries removed).run s).2 = { s with world := fun q => if q ∈ order.map Prod.fst then .air else s.world q } := by
  unfold mbJp at hres ⊢
  cases h : hmIterOrder entries removed with
  | none => rw [h] at hres; simp [pure, StateT.pure, StateT.run] at hres
  | some order =>
    refine ⟨order, rfl, ?_⟩
    have := airLoop_spec order s
    show ((do forIn order PUnit.unit airBody; pure true : M Bool).run s).2 = _
    simp only [StateT.run_bind]
    rw [this]; rfl

theorem contains_false_iff (l : List Pos) (q : Pos) : l.contains q = false ↔ q ∉ l := by
  simp

theorem zip_map_self {α β} (T : List α) (f : α → β) : T.zip (T.map f) = T.map (fun x => (x, f x)) := by
  induction T with
  | nil => rfl
  | cons a T ih => simp [ih]

theorem vac_mem (T : List Pos) (f : Pos → BS) (rem : List Pos) (order : List (Pos × BS))
    (h : hmIterOrder (T.map (fun x => (x, f x))) rem = some order) (q : Pos) :
    q ∈ order.map Prod.fst ↔ q ∈ T ∧ q ∉ rem := by
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h1, h2⟩ := (hmIterOrder_mem _ _ _ h e).1 he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
    exact ⟨hx, (contains_false_iff _ _).1 h2⟩
  · rintro ⟨hq, hr⟩
    exact ⟨(q, f q), (hmIterOrder_mem _ _ _ h _).2 ⟨List.mem_map.2 ⟨q, hq, rfl⟩, (contains_false_iff _ _).2 hr⟩, rfl⟩

theorem nodup_rev {α} {l : List α} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.2 (List.Pairwise.imp (fun {a b} hab e => hab e.symm) h)

theorem mbCore_spec (p : Pos) (dir : Dir) (sticky ext : Bool) (r : RSt) (t : St)
    (hok : BeOK t) (hnd : r.toPush.Nodup) (hpT : p ∉ r.toPush) (t' : St)
    (ht' : ((mbCore p dir sticky ext r).run t).2 = t') (hres : ((mbCore p dir sticky ext r).run t).1 = true) :
    let pd := if ext then dir else dir.opp
    BeOK t' ∧
    (∀ x ∈ r.toPush, t'.world (x.rel pd) = .moving false dir) ∧
    (∀ x ∈ r.toPush, t'.beAt (x.rel pd) = some (newB (x.rel pd) false dir (t.world x) dir ext false)) ∧
    (∀ x ∈ r.toPush, (∀ x' ∈ r.toPush, x'.rel pd ≠ x) → (ext = true → x ≠ p.rel dir) → t'.world x = .air) ∧
    (ext = true → t'.world (p.rel dir) = .moving sticky dir) ∧
    (ext = true → t'.beAt (p.rel dir) = some (newB (p.rel dir) sticky dir (.head sticky dir false) dir true true)) ∧
    (∀ q, q ∉ r.toPush → (∀ x ∈ r.toPush, x.rel pd ≠ q) → (ext = true → q ≠ p.rel dir) → t'.world q = t.world q) ∧
    (∀ q, (∀ x ∈ r.toPush, x.rel pd ≠ q) → (ext = true → q ≠ p.rel dir) → t'.beAt q = t.beAt q) := by
  intro pd
  obtain ⟨s1, hs1, hok1, hw1, ho1, hb1⟩ := pushLoop_spec dir pd ext (r.toPush.map (fun x => (x, t.world x))).reverse []
    t (by rw [List.map_reverse, List.map_map]; exact nodup_rev (by simpa [Function.comp_def] using hnd)) hok
  have e : (mbCore p dir sticky ext r).run t =
      (mbTail p dir sticky ext (r.toPush.map (fun x => (x, t.world x)))
        (([] : List Pos) ++ ((r.toPush.map (fun x => (x, t.world x))).reverse.map (fun e => e.1.rel pd)))).run s1 := by
    have : (mbCore p dir sticky ext r).run t =
        (mbTail p dir sticky ext (r.toPush.zip (r.toPush.map t.get))
          (((forIn (r.toPush.zip (r.toPush.map t.get)).reverse ([] : List Pos) (pushBody dir pd ext)).run t).1)).run
          ((forIn (r.toPush.zip (r.toPush.map t.get)).reverse ([] : List Pos) (pushBody dir pd ext)).run t).2 := rfl
    rw [this, zip_map_self]
    have h2 : (forIn (r.toPush.map (fun x => (x, t.get x))).reverse ([] : List Pos) (pushBody dir pd ext)).run t = _ := hs1
    rw [h2]; rfl
  generalize hE : r.toPush.map (fun x => (x, t.world x)) = E at *
  generalize hrem : ([] : List Pos) ++ E.reverse.map (fun e => e.1.rel pd) = remL at *
  have hmemR : ∀ q, q ∈ remL ↔ ∃ x ∈ r.toPush, x.rel pd = q := by
    intro q; rw [← hrem, ← hE]; simp
  have hwE : ∀ q, (∃ x ∈ r.toPush, x.rel pd = q) → s1.world q = .moving false dir := by
    intro q ⟨x, hx, hq⟩
    apply hw1 q
    rw [← hE]
    exact ⟨(x, t.world x), List.mem_reverse.2 (List.mem_map.2 ⟨x, hx, rfl⟩), hq⟩
  have hbE : ∀ x ∈ r.toPush, s1.beAt (x.rel pd) = some (newB (x.rel pd) false dir (t.world x) dir ext false) := by
    intro x hx
    have := hb1 (x, t.world x) (by rw [← hE]; exact List.mem_reverse.2 (List.mem_map.2 ⟨x, hx, rfl⟩))
    exact this
  have hoE : ∀ q, (∀ x ∈ r.toPush, x.rel pd ≠ q) → s1.world q = t.world q ∧ s1.beAt q = t.beAt q := by
    intro q hq
    apply ho1 q
    intro e he
    rw [← hE] at he
    obtain ⟨x, hx, rfl⟩ := by simpa using he
    exact hq x hx
  have hve : ∀ order, hmIterOrder E remL = some order → ∀ q, q ∈ order.map Prod.fst ↔ q ∈ r.toPush ∧ ¬ (∃ x ∈ r.toPush, x.rel pd = q) := by
    intro order h q
    rw [← hE] at h
    rw [vac_mem _ _ _ _ h q, hmemR]
  cases ext
  · -- retraction
    rw [mbTail_false] at e
    rw [e] at ht' hres
    obtain ⟨order, hord, hts⟩ := mbJp_spec E remL s1 hres
    rw [hts] at ht'
    subst ht'
    have hv := hve order hord
    refine ⟨hok1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hn : ¬ ((x.rel pd) ∈ order.map Prod.fst) := fun h => ((hv _).1 h).2 ⟨x, hx, rfl⟩
      show (if _ then _ else _) = _
      rw [if_neg hn]; exact hwE _ ⟨x, hx, rfl⟩
    · intro x hx
      exact hbE x hx
    · intro x hx hnd' _
      show (if _ then _ else _) = _
      rw [if_pos ((hv x).2 ⟨hx, fun ⟨x', hx', h⟩ => hnd' x' hx' h⟩)]
    · intro h; cases h
    · intro h; cases h
    · intro q hq hd _
      show (if _ then _ else _) = _
      rw [if_neg (fun h => hq ((hv q).1 h).1)]
      exact (hoE q hd).1
    · intro q hd _
      exact (hoE q hd).2
  · -- extension
    have hpd : pd = dir := by simp [pd]
    rw [mbTail_true] at e
    rw [e] at ht' hres
    obtain ⟨s2, hs2⟩ : ∃ s2, ((addBE (p.rel dir) (.moving sticky dir) (.head sticky dir false) dir true true).run s1).2 = s2 := ⟨_, rfl⟩
    obtain ⟨hw2, hok2, hba, hbo⟩ := addBE_view (p.rel dir) sticky dir (.head sticky dir false) dir true true s1 hok1 s2 hs2
    have hres' : ((mbJp E (remL ++ [p.rel dir])).run s2).1 = true := by rw [← hs2]; exact hres
    obtain ⟨order, hord, hts⟩ := mbJp_spec E (remL ++ [p.rel dir]) s2 hres'
    have ht2 : t' = ((mbJp E (remL ++ [p.rel dir])).run s2).2 := by rw [← ht', ← hs2]; rfl
    rw [hts] at ht2
    subst ht2
    have hv : ∀ q, q ∈ order.map Prod.fst ↔ q ∈ r.toPush ∧ ¬ ((∃ x ∈ r.toPush, x.rel pd = q) ∨ q = p.rel dir) := by
      intro q
      rw [← hE] at hord
      rw [vac_mem _ _ _ _ hord q, List.mem_append, hmemR]
      simp
    have hxa : ∀ x ∈ r.toPush, x.rel pd ≠ p.rel dir := by
      intro x hx h
      rw [hpd] at h
      exact hpT (rel_inj dir h ▸ hx)
    have hdest : ∀ x ∈ r.toPush, x.rel pd ∉ order.map Prod.fst := fun x hx h =>
      ((hv _).1 h).2 (Or.inl ⟨x, hx, rfl⟩)
    refine ⟨hok2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      show (if _ then _ else _) = _
      rw [if_neg (hdest x hx), hw2]
      simp [updFun, hxa x hx, hwE _ ⟨x, hx, rfl⟩]
    · intro x hx
      show s2.beAt _ = _
      rw [hbo _ (hxa x hx)]
      exact hbE x hx
    · intro x hx hnd' hne
      show (if _ then _ else _) = _
      rw [if_pos ((hv x).2 ⟨hx, fun h => h.elim (fun ⟨x', hx', h⟩ => hnd' x' hx' h) (fun h => hne rfl h)⟩)]
    · intro _
      show (if _ then _ else _) = _
      rw [if_neg (fun h => ((hv _).1 h).2 (Or.inr rfl)), hw2]
      simp [updFun]
    · intro _
      show s2.beAt _ = _
      exact hba
    · intro q hq hd hne
      show (if _ then _ else _) = _
      rw [if_neg (fun h => hq ((hv q).1 h).1), hw2]
      simp [updFun, hne rfl, (hoE q hd).1]
    · intro q hd hne
      show s2.beAt _ = _
      rw [hbo q (hne rfl)]
      exact (hoE q hd).2

/-! ## accounting of the shadow -/

theorem resolve_start (s : St) (p : Pos) (d : Dir) (r : RSt)
    (h : resolve s p d true = some (true, r)) (hd : r.toDestroy = []) :
    (s.get (p.rel d)).isAir = true ∨ Pushed (s.get (p.rel d)) = true := by
  unfold resolve at h
  dsimp only at h
  simp only [ite_true] at h
  split at h
  · split at h
    · rename_i h2
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h
      simp at hd
    · simp at h
  · rename_i hp
    have hp' : s.isPushable (s.get (p.rel d)) (p.rel d) d false d = true := by simpa [RCtx.mk'] using hp
    by_cases ha : (s.get (p.rel d)).isAir = true
    · exact Or.inl ha
    · exact Or.inr (pushed_of_pushable s _ _ _ _ _ (by simpa using ha) hp')

/-- The accounting of a push: S = |T| blocks, 3 weight units each. -/
theorem acq_move' (Va Vb : View) (T : List Pos) (d : Dir) (hTn : T.Nodup)
    (hT : ∀ x ∈ T, Pushed (Va.world x) = true)
    (hCl : ∀ x ∈ T, Va.world (x.rel d) = .air ∨ x.rel d ∈ T)
    (hY : ∀ x ∈ T, Vb.real (x.rel d) = true ∧ Vb.w (x.rel d) = 3)
    (hV : ∀ x ∈ T, (∀ x' ∈ T, x'.rel d ≠ x) → Vb.real x = false)
    (pp : Pos) (G' : Nat) (hppT : pp ∉ T) (hppY : ∀ x ∈ T, x.rel d ≠ pp) (hpp : 0 < G' → Vb.real pp = true)
    (hO : ∀ q, q ∉ T → (∀ x ∈ T, x.rel d ≠ q) → (Vb.real q = true → Va.real q = true) ∧
        (Vb.real q = true → Va.w q + (if q = pp then G' else 0) ≤ Vb.w q)) :
    AV T.length (3 * T.length + G') Va Vb := by
  intro u L hu hLn hLa hLb
  have hYn := map_rel_nodup d hTn
  have hTL : ∀ x ∈ T, x ∈ L := fun x hx => hLa x (by
    have := Pushed_realV Va x (hT x hx); exact real_ne_air _ _ this)
  have hYL : ∀ y ∈ T.map (fun x => x.rel d), y ∈ L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hLb _ (real_ne_air _ _ (hY x hx).1)
  generalize hYdef : T.map (fun x => x.rel d) = Y at hYn hYL
  have hYmem : ∀ q, q ∈ Y ↔ ∃ x ∈ T, x.rel d = q := by
    intro q; rw [← hYdef]; simp
  have hYlen : Y.length = T.length := by rw [← hYdef]; simp
  -- the ideal real indicator
  let ra : Pos → Int := fun q => if Va.real q then 1 else 0
  let rb : Pos → Int := fun q => if Vb.real q then 1 else 0
  let rf : Pos → Int := fun q => if q ∈ Y then 1 else if q ∈ T then 0 else ra q
  have hra_T : ∀ q ∈ T, ra q = 1 := fun q hq => by simp [ra, Pushed_realV Va q (hT q hq)]
  have hra_Y : ∀ q, q ∈ Y → q ∉ T → ra q = 0 := by
    intro q hq hqT
    obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hq
    rcases hCl x hx with h | h
    · have : Va.real (x.rel d) = false := by
        unfold View.real; rw [h]; simp [realBS]
      simp [ra, this]
    · exact absurd h hqT
  have hrf_le : ∀ q ∈ L, rb q ≤ rf q := by
    intro q _
    by_cases hqY : q ∈ Y
    · simp [rf, hqY, rb]; split <;> omega
    · by_cases hqT : q ∈ T
      · have hv := hV q hqT (fun x' hx' h => hqY ((hYmem q).2 ⟨x', hx', h⟩))
        simp [rf, hqY, hqT, rb, hv]
      · have ho := hO q hqT (fun x hx h => hqY ((hYmem q).2 ⟨x, hx, h⟩))
        simp only [rf, hqY, hqT, if_false, rb, ra]
        by_cases h : Vb.real q = true
        · simp [h, ho.1 h]
        · simp [h]; split <;> omega
  have hrf_diff : ∀ q ∈ L, rf q - ra q = (if q ∈ Y then 1 else 0) - (if q ∈ T then 1 else 0) := by
    intro q _
    by_cases hqY : q ∈ Y <;> by_cases hqT : q ∈ T
    · simp [rf, hqY, hqT, hra_T q hqT]
    · simp [rf, hqY, hqT, hra_Y q hqY hqT]
    · simp [rf, hqY, hqT, hra_T q hqT]
    · simp [rf, hqY, hqT]
  have hsum_diff : sumL L (fun q => rf q - ra q) = 0 := by
    rw [sumL_congr hrf_diff, sumL_sub]
    have e1 := sumL_mem L hLn Y hYn hYL (fun _ => 1)
    have e2 := sumL_mem L hLn T hTn hTL (fun _ => 1)
    rw [e1, e2, sumL_len, sumL_len, hYlen]; omega
  have hsum_rf : sumL L rf = sumL L ra := by
    have := sumL_sub L rf ra
    omega
  have hcnt_a : (cnt L Va : Int) = sumL L ra := cnt_eq L Va
  have hcnt_b : (cnt L Vb : Int) = sumL L rb := cnt_eq L Vb
  have hle : sumL L rb ≤ sumL L rf := sumL_le hrf_le
  refine ⟨by omega, fun he => ?_⟩
  have heq : ∀ q ∈ L, rb q = rf q := by
    apply sumL_eq_of_le hrf_le
    omega
  have hmapsum : ∀ (g : Pos → Int), sumL Y g = sumL T (fun x => g (x.rel d)) := by
    intro g; rw [← hYdef]; exact sumL_map T _ g
  have hpb : ∀ q, (if Vb.real q then dot u q else 0) = rb q * dot u q := by
    intro q; by_cases h : Vb.real q = true <;> simp [rb, h]
  have hpa : ∀ q, (if Va.real q then dot u q else 0) = ra q * dot u q := by
    intro q; by_cases h : Va.real q = true <;> simp [ra, h]
  have hphi_b : phi L u Vb = sumL L (fun q => rf q * dot u q) := by
    rw [phi_eq, sumL_congr (fun q _ => hpb q)]
    exact sumL_congr (fun q hq => by rw [heq q hq])
  have hphi_a : phi L u Va = sumL L (fun q => ra q * dot u q) := by
    rw [phi_eq, sumL_congr (fun q _ => hpa q)]
  have hpt : ∀ q ∈ L, rf q * dot u q = ra q * dot u q +
      ((if q ∈ Y then dot u q else 0) - (if q ∈ T then dot u q else 0)) := by
    intro q hq
    have e : rf q = ra q + ((if q ∈ Y then 1 else 0) - (if q ∈ T then 1 else 0)) := by
      have := hrf_diff q hq; omega
    rw [e]
    by_cases hqY : q ∈ Y <;> by_cases hqT : q ∈ T <;> simp [hqY, hqT, Int.add_mul, Int.sub_mul]
  have hphi_diff : sumL L (fun q => rf q * dot u q) = sumL L (fun q => ra q * dot u q) +
      (sumL T (fun x => dot u (x.rel d)) - sumL T (fun x => dot u x)) := by
    rw [sumL_congr hpt, sumL_add, sumL_sub,
      sumL_mem L hLn Y hYn hYL (dot u), sumL_mem L hLn T hTn hTL (dot u), hmapsum]
  have hdot : sumL T (fun x => dot u (x.rel d)) ≤ sumL T (fun x => dot u x) + T.length := by
    have := sumL_le (L := T) (f := fun x => dot u (x.rel d)) (g := fun x => dot u x + 1)
      (fun x _ => dot_rel u hu x d)
    rw [sumL_add, show sumL T (fun _ => (1 : Int)) = T.length by rw [sumL_len]; omega] at this
    exact this
  -- weights
  let wa : Pos → Int := fun q => (Va.w q : Int)
  let wb : Pos → Int := fun q => (Vb.w q : Int)
  have hpot_pt : ∀ q ∈ L, rb q * wb q ≥ ra q * wa q + 3 * (if q ∈ Y then 1 else 0) + (if q = pp then (G' : Int) else 0) := by
    intro q _
    have hq := heq q ‹_›
    by_cases hqY : q ∈ Y
    · have hne : q ≠ pp := by
        obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hqY
        exact hppY x hx
      obtain ⟨x, hx, rfl⟩ := (hYmem q).1 hqY
      have h1 := hY x hx
      have h0 : ra (x.rel d) * wa (x.rel d) = 0 := by
        by_cases hqT : x.rel d ∈ T
        · have := Pushed_w0 Va _ (hT _ hqT); simp [wa, this]
        · simp [hra_Y _ hqY hqT]
      have e1 : rb (x.rel d) = 1 := by simp [rb, h1.1]
      simp [e1, wb, wa, h1.2, hqY, hne] at h0 ⊢
      omega
    · by_cases hqT : q ∈ T
      · have h0 : wa q = 0 := by have := Pushed_w0 Va _ (hT _ hqT); simp [wa, this]
        have hne : q ≠ pp := fun h => hppT (h ▸ hqT)
        have : rb q = 0 := by rw [hq]; simp [rf, hqY, hqT]
        simp [this, h0, hqY, hne]
      · have : rb q = ra q := by rw [hq]; simp [rf, hqY, hqT]
        have ho := hO q hqT (fun x hx h => hqY ((hYmem q).2 ⟨x, hx, h⟩))
        simp only [hqY, if_false, this, Int.mul_zero, Int.add_zero]
        by_cases hr : Vb.real q = true
        · have h1 : ra q = 1 := by simp [ra, ho.1 hr]
          have h2 := ho.2 hr
          by_cases hqp : q = pp
          · rw [if_pos hqp] at h2 ⊢
            simp only [h1, wa, wb, Int.one_mul]; exact_mod_cast h2
          · rw [if_neg hqp] at h2 ⊢
            simp only [h1, wa, wb, Int.one_mul, Int.add_zero, Nat.add_zero] at h2 ⊢; exact_mod_cast h2
        · have : ra q = 0 := by
            have : rb q = 0 := by simp [rb, hr]
            omega
          by_cases hqp : q = pp
          · subst hqp
            have : G' = 0 := by
              by_cases hG : 0 < G'
              · exact absurd (hpp hG) hr
              · omega
            simp [*]
          · simp [this, hqp]
  have hpot : (3 * T.length + G' : Int) + sumL L (fun q => ra q * wa q) ≤ sumL L (fun q => rb q * wb q) := by
    have h1 := sumL_le (L := L) (f := fun q => ra q * wa q + 3 * (if q ∈ Y then 1 else 0) + (if q = pp then (G' : Int) else 0))
      (g := fun q => rb q * wb q) (fun q hq => hpot_pt q hq)
    have e3 : sumL L (fun q => 3 * (if q ∈ Y then (1 : Int) else 0)) = 3 * T.length := by
      rw [sumL_congr (g := fun q => if q ∈ Y then (3 : Int) else 0) (fun q _ => by
        by_cases h : q ∈ Y <;> simp [h]), sumL_mem L hLn Y hYn hYL (fun _ => 3), sumL_len, hYlen]
    have e4 : sumL L (fun q => if q = pp then (G' : Int) else 0) = G' := by
      by_cases hG : 0 < G'
      · have hpL : pp ∈ L := hLb pp (real_ne_air _ _ (hpp hG))
        rw [sumL_single L hLn pp hpL (fun _ => (G' : Int))]
      · have : G' = 0 := by omega
        subst this; simp [sumL_zero]
    rw [sumL_add, sumL_add, e3, e4] at h1
    omega
  have hpot_a : (pot L Va : Int) = sumL L (fun q => ra q * wa q) := by
    rw [pot_eq]; apply sumL_congr; intro q _; by_cases h : Va.real q = true <;> simp [ra, wa, h]
  have hpot_b : (pot L Vb : Int) = sumL L (fun q => rb q * wb q) := by
    rw [pot_eq]; apply sumL_congr; intro q _; by_cases h : Vb.real q = true <;> simp [rb, wb, h]
  constructor
  · have : phi L u Vb ≤ phi L u Va + T.length := by rw [hphi_b, hphi_a, hphi_diff]; omega
    exact this
  · omega


theorem rel_two (p : Pos) (d : Dir) : p.rel d 2 = (p.rel d).rel d := by
  have := rel_step p d 1
  rw [show ((1 : Int) + 1) = 2 from rfl] at this
  exact this.symm

theorem w_piston_nm (V : View) (p : Pos) (s : Bool) (f : Dir) (hp : V.world p = .piston s f true)
    (hz : ∀ s' f', V.world (p.rel f 2) ≠ .moving s' f') : V.w p = 0 := by
  unfold View.w
  rw [hp]
  dsimp only
  cases hh : V.world (p.rel f 2) with
  | moving s' f' => exact absurd hh (hz s' f')
  | _ => rfl

theorem w_piston_mv (V : View) (p : Pos) (s : Bool) (f : Dir) (hp : V.world p = .piston s f true)
    (a : Bool) (g : Dir) (hz : V.world (p.rel f 2) = .moving a g) (b : BEV) (hb : V.be (p.rel f 2) = some b)
    (h1 : b.extending = true) (h2 : b.dir = f) (h3 : b.source = false) (h4 : realBS b.moved = true) :
    V.w p = rem b := by
  unfold View.w
  rw [hp]
  dsimp only
  rw [hz, hb]
  have hf : (f == f) = true := by cases f <;> rfl
  simp [h1, h2, h3, h4, hf]

/-- a cell that is unchanged, looking only at unchanged cells or at non-moving ones, loses no weight. -/
theorem w_mono (Va Vb : View) (q : Pos) (hq : Vb.world q = Va.world q ∧ Vb.be q = Va.be q)
    (hz : ∀ z, (Vb.world z = Va.world z ∧ Vb.be z = Va.be z) ∨ (∀ s f, Va.world z ≠ .moving s f)) :
    Va.w q ≤ Vb.w q := by
  have h1 : Vb.w q = Va.w q ∨ ∃ s f, Va.world q = .piston s f true := by
    unfold View.w
    rw [hq.1, hq.2]
    cases hh : Va.world q with
    | piston s f e =>
      cases e
      · left; rfl
      · right; exact ⟨s, f, rfl⟩
    | _ => left; rfl
  rcases h1 with h | ⟨s, f, hp⟩
  · omega
  · rcases hz (q.rel f 2) with ⟨e1, e2⟩ | hnm
    · have : Vb.w q = Va.w q := by
        unfold View.w
        rw [hq.1, hp]
        dsimp only
        rw [e1, e2]
      omega
    · rw [w_piston_nm Va q s f hp hnm]; exact Nat.zero_le _

theorem real_congr (Va Vb : View) (q : Pos) (h1 : Vb.world q = Va.world q) (h2 : Vb.be q = Va.be q) :
    Vb.real q = Va.real q := by
  unfold View.real; rw [h1, h2]

/-- [E4'] the corrected statement of E4: extra hypotheses `BeOK t` (block-entity map sanity; part of `Inv`)
    and `t.world p ≠ air` (p is the piston cell); the pusher conjunct is stated for a piston cell. -/
def MbCoreAV' : Prop :=
  ∀ p dir sticky ext r (t : St), LiveMv t → BeOK t → t.world p ≠ .air → resolve t p dir ext = some (true, r) →
    ((mbCore p dir sticky ext r).run t).1 = true →
    let t' := ((mbCore p dir sticky ext r).run t).2
    AV r.toPush.length
      (3 * r.toPush.length + (if ext && r.toPush != [] && (t.world p == .piston sticky dir true) then 3 else 0))
      t.view t'.view ∧
    LiveMv t' ∧ BeOK t' ∧ t'.world p = t.world p ∧ t'.beAt p = t.beAt p ∧
    (∀ q, t'.world q ≠ .air → t.world q ≠ .air ∨ (t'.world q).isMoving = true) ∧
    (ext = true → r.toPush ≠ [] →
      (∀ e, t.world p = .piston sticky dir e → t'.view.w p = if e then 3 else 0) ∧
      (∀ e, (wr t' p (.piston sticky dir e)).view.w p = if e then 3 else 0))

theorem mbCoreAV' : MbCoreAV' := by
  intro p dir sticky ext r t hlive hok hpa hres hrun t'
  obtain ⟨hd0, hnd, hlen, hP, hstart, hcl⟩ := resolve_facts t p dir ext r hres
  have hpT : p ∉ r.toPush := fun h => (hP p h).2 rfl
  obtain ⟨hok', hWd, hBd, hWv, hWa, hBa, hWo, hBo⟩ := mbCore_spec p dir sticky ext r t hok hnd hpT t' rfl hrun
  generalize hpd : (if ext = true then dir else dir.opp) = pd at *
  have hpd1 : ext = true → pd = dir := fun he => by rw [← hpd]; simp [he]
  have hnmT : ∀ x ∈ r.toPush, ∀ s f, t.world x ≠ .moving s f := fun x hx => Pushed_nm (hP x hx).1
  have hdnm : ∀ x ∈ r.toPush, ∀ s f, t.world (x.rel pd) ≠ .moving s f := by
    intro x hx s f
    rcases hcl x hx with h | h
    · exact hnmT _ h s f
    · intro e; have : t.get (x.rel pd) = t.world (x.rel pd) := rfl
      rw [this] at h; rw [h] at e; cases e
  have hstartnm : ext = true → ∀ s f, t.world (p.rel dir) ≠ .moving s f := by
    intro he s f
    subst he
    rcases resolve_start t p dir r hres hd0 with h | h
    · intro e
      have hh : t.world (p.rel dir) = .air := isAir_eq _ h
      rw [hh] at e; cases e
    · exact Pushed_nm h s f
  have hchg : ∀ z, (t'.world z = t.world z ∧ t'.beAt z = t.beAt z) ∨ (∀ s f, t.world z ≠ .moving s f) := by
    intro z
    by_cases hz : z ∈ r.toPush
    · exact Or.inr (hnmT z hz)
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = z
    · obtain ⟨x, hx, rfl⟩ := hd
      exact Or.inr (hdnm x hx)
    by_cases ha : ext = true ∧ z = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      exact Or.inr (hstartnm he)
    · exact Or.inl ⟨hWo z hz (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩),
        hBo z (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)⟩
  have hzm : ∀ z, (t'.view.world z = t.view.world z ∧ t'.view.be z = t.view.be z) ∨
      (∀ s f, t.view.world z ≠ .moving s f) := by
    intro z
    rcases hchg z with ⟨h1, h2⟩ | h
    · left; exact ⟨h1, by simp only [St.view]; rw [h2]⟩
    · right; exact h
  have hbeDest : ∀ x ∈ r.toPush, t'.view.be (x.rel pd) = some ⟨t.world x, 0, ext, dir, false⟩ := by
    intro x hx
    simp only [St.view]; rw [hBd x hx]; rfl
  have hY : ∀ x ∈ r.toPush, t'.view.real (x.rel pd) = true ∧ t'.view.w (x.rel pd) = 3 := by
    intro x hx
    have hw : t'.view.world (x.rel pd) = .moving false dir := hWd x hx
    refine ⟨?_, ?_⟩
    · unfold View.real; rw [hw, hbeDest x hx]
      exact Pushed_real (hP x hx).1
    · unfold View.w; rw [hw, hbeDest x hx]; rfl
  have hV : ∀ x ∈ r.toPush, (∀ x' ∈ r.toPush, x'.rel pd ≠ x) → t'.view.real x = false := by
    intro x hx hnd'
    by_cases ha : ext = true ∧ x = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      unfold View.real
      show (match t'.world (p.rel dir) with
        | .moving .. => match (t'.beAt (p.rel dir)).map BE.v with
          | some b => realBS b.moved
          | none => false
        | st => realBS st) = false
      rw [hWa he, hBa he]; rfl
    · have := hWv x hx hnd' (fun he h => ha ⟨he, h⟩)
      unfold View.real
      show (match t'.world x with
        | .moving .. => match (t'.beAt x).map BE.v with
          | some b => realBS b.moved
          | none => false
        | st => realBS st) = false
      rw [this]; rfl
  have hppY : ∀ x ∈ r.toPush, x.rel pd ≠ p := by
    intro x hx h
    rcases hcl x hx with h' | h'
    · rw [h] at h'; exact hpT h'
    · rw [h] at h'; exact hpa h'
  have hparm : ext = true → p ≠ p.rel dir := fun _ h => rel_ne_self p dir 1 (by decide) h.symm
  have hVp : t'.world p = t.world p := hWo p hpT hppY (fun he h => hparm he h)
  have hBp : t'.beAt p = t.beAt p := hBo p hppY (fun he h => hparm he h)
  have hpush : ext = true → r.toPush ≠ [] → t.world p = .piston sticky dir true →
      t.view.w p = 0 ∧ t'.view.w p = 3 := by
    intro he hne hp
    have harm : p.rel dir ∈ r.toPush := by
      have := hstart hne
      rwa [if_pos he] at this
    have hz2 : p.rel dir 2 = (p.rel dir).rel pd := by rw [rel_two, hpd1 he]
    refine ⟨w_piston_nm t.view p sticky dir hp (fun s' f' => by rw [hz2]; exact hdnm _ harm s' f'), ?_⟩
    have hw : t'.view.world (p.rel dir 2) = .moving false dir := by
      show t'.world (p.rel dir 2) = _
      rw [hz2]; exact hWd _ harm
    have hb : t'.view.be (p.rel dir 2) = some ⟨t.world (p.rel dir), 0, true, dir, false⟩ := by
      rw [hz2, hbeDest _ harm, he]
    have := w_piston_mv t'.view p sticky dir (by show t'.world p = _; rw [hVp, hp]) false dir hw _ hb rfl rfl rfl
      (Pushed_real (hP _ harm).1)
    rw [this]; rfl
  have hwr : ext = true → r.toPush ≠ [] → ∀ e, (wr t' p (.piston sticky dir e)).view.w p = if e then 3 else 0 := by
    intro he hne e
    have harm : p.rel dir ∈ r.toPush := by
      have := hstart hne
      rwa [if_pos he] at this
    have hz2 : p.rel dir 2 = (p.rel dir).rel pd := by rw [rel_two, hpd1 he]
    have hne2 : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
    cases e
    · simp [View.w, St.view, wr, updFun]
    · have hw : (wr t' p (.piston sticky dir true)).view.world (p.rel dir 2) = .moving false dir := by
        show updFun t'.world p _ (p.rel dir 2) = _
        rw [updFun, if_neg hne2, hz2]; exact hWd _ harm
      have hb : (wr t' p (.piston sticky dir true)).view.be (p.rel dir 2) =
          some ⟨t.world (p.rel dir), 0, true, dir, false⟩ := by
        show (t'.beAt (p.rel dir 2)).map BE.v = _
        rw [hz2, hBd _ harm, he]; rfl
      have := w_piston_mv (wr t' p (.piston sticky dir true)).view p sticky dir
        (by show updFun t'.world p _ p = _; simp [updFun]) false dir hw _ hb rfl rfl rfl
        (Pushed_real (hP _ harm).1)
      rw [this]; rfl
  have hcI : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true ↔
      (ext = true ∧ r.toPush ≠ [] ∧ t.world p = .piston sticky dir true) := by
    simp [and_assoc]
  have hpp : ∀ G' : Nat, (G' = if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0) →
      0 < G' → t'.view.real p = true := by
    intro G' hG hG0
    by_cases hc : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true
    · obtain ⟨_, _, hp⟩ := hcI.1 hc
      show t'.view.real p = true
      rw [real_of_nonmoving _ _ (by show ∀ s f, t'.world p ≠ _; rw [hVp, hp]; intro s f h; cases h)]
      show realBS (t'.world p) = true
      rw [hVp, hp]; rfl
    · rw [if_neg hc] at hG; omega
  have harmR : ext = true → t'.view.real (p.rel dir) = false := by
    intro he
    unfold View.real
    show (match t'.world (p.rel dir) with
      | .moving .. => match (t'.beAt (p.rel dir)).map BE.v with
        | some b => realBS b.moved
        | none => false
      | st => realBS st) = false
    rw [hWa he, hBa he]; rfl
  have hO : ∀ q, q ∉ r.toPush → (∀ x ∈ r.toPush, x.rel pd ≠ q) →
      (t'.view.real q = true → t.view.real q = true) ∧
      (t'.view.real q = true → t.view.w q +
        (if q = p then (if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0) else 0)
          ≤ t'.view.w q) := by
    intro q hqT hqd
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      have := harmR he
      exact ⟨fun h => (by rw [this] at h; cases h), fun h => (by rw [this] at h; cases h)⟩
    · have h1 := hWo q hqT hqd (fun he h => ha ⟨he, h⟩)
      have h2 := hBo q hqd (fun he h => ha ⟨he, h⟩)
      have hv : t'.view.world q = t.view.world q ∧ t'.view.be q = t.view.be q :=
        ⟨h1, by simp only [St.view]; rw [h2]⟩
      refine ⟨fun h => by rw [← real_congr _ _ q hv.1 hv.2]; exact h, fun h => ?_⟩
      have hm := w_mono t.view t'.view q hv hzm
      by_cases hq : q = p
      · subst hq
        rw [if_pos rfl]
        by_cases hc : (ext && r.toPush != [] && (t.world q == .piston sticky dir true)) = true
        · obtain ⟨he, hne, hp⟩ := hcI.1 hc
          have := hpush he hne hp
          rw [if_pos hc]; omega
        · rw [if_neg hc]; omega
      · rw [if_neg hq]; omega
  refine ⟨?_, ?_, hok', hVp, hBp, ?_, fun hext hne => ⟨?_, hwr hext hne⟩⟩
  · exact acq_move' t.view t'.view r.toPush pd hnd (fun x hx => (hP x hx).1) (fun x hx => Or.symm (hcl x hx))
      hY hV p _ hpT hppY (hpp _ rfl) hO
  · intro q hq
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = q
    · obtain ⟨x, hx, rfl⟩ := hd
      rw [hWd x hx]; rfl
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      rw [hWa he]; rfl
    have h2 := hBo q (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)
    rw [h2] at hq
    have hm := hlive q hq
    have hqT : q ∉ r.toPush := fun h => by
      cases hh : t.world q with
      | moving s f => exact hnmT q h s f hh
      | _ => rw [hh] at hm; cases hm
    rw [hWo q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)]
    exact hm
  · intro q hq
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = q
    · obtain ⟨x, hx, rfl⟩ := hd
      right; rw [hWd x hx]; rfl
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      right; rw [hWa he]; rfl
    by_cases hqT : q ∈ r.toPush
    · exfalso; apply hq
      exact hWv q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)
    · left
      rw [← hWo q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)]
      exact hq
  · intro e hpe
    by_cases hp : e = true
    · subst hp
      exact (hpush hext hne hpe).2
    · have : e = false := by simpa using hp
      subst this
      simp [View.w, St.view, hVp, hpe]

end UM.Speed
