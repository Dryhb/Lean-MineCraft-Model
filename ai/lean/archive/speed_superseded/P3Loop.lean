import UM.Speed.P3Beta
namespace UM.Speed.X
open UM UM.Speed

/-- extra hypothesis (true in every reachable state): no block entity carries a moving piston as its block. -/
def MvOK (s : St) : Prop := ∀ id : Nat, id < s.bes.size → ((s.bes[id]!).moved).isMoving = false

/-- the facts about the phase's start state that the loop uses -/
structure AInv (a : St) (l : List Nat) : Prop where
  nodup : l.Nodup
  once : ∀ w₁ ∈ l, ∀ w₂ ∈ l, ∀ id : Nat, a.wr[w₁]! = some id → a.wr[w₂]! = some id →
    (a.bes[id]!).removed = false → w₁ = w₂
  lm : ∀ id : Nat, id < a.bes.size → (a.bes[id]!).removed = false → (a.bes[id]!).hasLevel = true →
    a.beMap (a.bes[id]!).pos = some id

/-- BEs not bound to an already processed wrapper are untouched -/
def U (a : St) (done : List Nat) (b : St) : Prop :=
  ∀ id : Nat, (∀ w ∈ done, a.wr[w]! ≠ some id) → b.bes[id]! = a.bes[id]!

def tbBody (n : Nat) (w : Nat) (kept : List Nat) : M (ForInStep (List Nat)) := do
  let s ← get
  match s.wr[w]! with
  | none => pure (ForInStep.yield kept)
  | some id =>
    if s.bes[id]!.removed = true then pure (ForInStep.yield kept)
    else do
      boundTick n id
      pure (ForInStep.yield (kept ++ [w]))

theorem default_hasLevel : ((default : BE).hasLevel) = false := rfl

theorem tbBody_run (n w kept) (b : St) : (tbBody n w kept).run b =
    match b.wr[w]! with
    | none => (ForInStep.yield kept, b)
    | some id => if b.bes[id]!.removed = true then (ForInStep.yield kept, b)
      else (ForInStep.yield (kept ++ [w]), ((boundTick n id).run b).2) := by
  unfold tbBody
  rw [getA']
  cases h : b.wr[w]! with
  | none => rfl
  | some id =>
    simp only []
    by_cases hr : b.bes[id]!.removed = true
    · simp only [hr, ite_true]; rfl
    · simp only [hr, ite_false]; rfl

theorem boundTick_run (n id : Nat) (b : St) : ((boundTick n id).run b).2 =
    if (!(b.bes[id]!).removed && (b.bes[id]!).hasLevel) = true then
      (match b.get (b.bes[id]!).pos with
       | .moving .. => ((beTick n id).run b).2
       | _ => b)
    else b := by
  unfold boundTick
  rw [getA']
  dsimp only
  by_cases c : (!(b.bes[id]!).removed && (b.bes[id]!).hasLevel) = true
  · simp only [c, ite_true]
    cases hw : b.get (b.bes[id]!).pos <;> rfl
  · simp only [c, ite_false]; rfl

theorem step_tick (n : Nat) (a b : St) (l done rest : List Nat) (w : Nat) (id : Nat)
    (hl : l = done ++ w :: rest) (AI : AInv a l) (MV : MvOK a) (hPh : Ph a b) (hU : U a done b)
    (hwr : b.wr[w]! = some id) (hr : (b.bes[id]!).removed = false) :
    (Ph a ((boundTick n id).run b).2 ∧ U a (done ++ [w]) ((boundTick n id).run b).2) ∨
      ((boundTick n id).run b).2.oos.isSome = true := by
  have hUw : U a (done ++ [w]) b := fun j hj => hU j (fun w' hw' => hj w' (List.mem_append_left _ hw'))
  rw [boundTick_run]
  by_cases c : (!(b.bes[id]!).removed && (b.bes[id]!).hasLevel) = true
  · simp only [c, ite_true]
    have hlv : (b.bes[id]!).hasLevel = true := by simpa [hr] using c
    have hidb : id < b.bes.size := by
      by_cases hc : id < b.bes.size
      · exact hc
      · have := getElem!_oob b.bes id hc
        rw [this] at hlv; cases hlv
    have hida : id < a.bes.size := by rw [← hPh.size]; exact hidb
    cases hw : b.get (b.bes[id]!).pos with
    | moving sg fg =>
      simp only []
      -- the BE is untouched so far
      have hwa : a.wr[w]! = some id := by
        rcases hPh.wr w with h | h
        · rw [hwr] at h; cases h
        · rw [← h]; exact hwr
      have hra : (a.bes[id]!).removed = false := by
        cases h : (a.bes[id]!).removed
        · rfl
        · have := (hPh.fld id hida).2.2.2.2.2.2.2.1 h; rw [hr] at this; cases this
      have hUid : b.bes[id]! = a.bes[id]! := by
        apply hU
        intro w' hw' hwa'
        have hwl : w' ∈ l := by rw [hl]; exact List.mem_append_left _ hw'
        have hwl2 : w ∈ l := by rw [hl]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have := AI.once w' hwl w hwl2 id hwa' hwa hra
        subst this
        have hnd := AI.nodup
        rw [hl] at hnd
        have := (List.nodup_append.1 hnd).2.2 w' hw' w' (List.mem_cons_self ..)
        exact this rfl
      have hlva : (a.bes[id]!).hasLevel = true := by
        have := (hPh.fld id hida).2.2.2.2.2.1; rw [← this]; exact hlv
      have hmap : a.beMap (a.bes[id]!).pos = some id := AI.lm id hida hra hlva
      have hposeq : (b.bes[id]!).pos = (a.bes[id]!).pos := by rw [hUid]
      have hMv : ((b.bes[id]!).moved).isMoving = false := by rw [hUid]; exact MV id hida
      have hbmap : b.beMap (b.bes[id]!).pos = some id := by
        rw [hposeq]
        rcases hPh.bm (a.bes[id]!).pos with h | ⟨-, h⟩
        · rw [h]; exact hmap
        · have := h id hmap
          rw [hUid, hra] at this; cases this
      have hwm : (b.world (b.bes[id]!).pos).isMoving = true := by
        have : b.world (b.bes[id]!).pos = BS.moving sg fg := hw
        rw [this]; rfl
      cases n with
      | zero =>
        right
        show (((beTick 0 id).run b).2).oos.isSome = true
        unfold beTick; exact outOfFuel_oos b
      | succ k =>
        rcases beTick_spec k b id hidb hr hbmap hwm hMv with ts | hos
        · left
          rw [hposeq] at hw
          refine ⟨hPh.tick ts hida hUid hra hmap (by rw [← hposeq]; exact hwm), ?_⟩
          intro j hj
          by_cases hjj : j = id
          · subst hjj; exact absurd hwa (hj w (List.mem_append_right _ (List.mem_singleton_self _)))
          · rw [ts.other j hjj]; exact hUw j (fun w' hw' => hj w' hw')
        · right; exact hos
    | _ => left; exact ⟨hPh, hUw⟩
  · simp only [c, ite_false]
    left; exact ⟨hPh, hUw⟩

theorem step_body (n : Nat) (a b : St) (l done rest : List Nat) (w : Nat) (kept : List Nat)
    (hl : l = done ++ w :: rest) (AI : AInv a l) (MV : MvOK a) (hPh : Ph a b) (hU : U a done b) :
    (Ph a ((tbBody n w kept).run b).2 ∧ U a (done ++ [w]) ((tbBody n w kept).run b).2) ∨
      ((tbBody n w kept).run b).2.oos.isSome = true := by
  have hUw : U a (done ++ [w]) b := fun j hj => hU j (fun w' hw' => hj w' (List.mem_append_left _ hw'))
  rw [tbBody_run]
  cases hwr : b.wr[w]! with
  | none => left; exact ⟨hPh, hUw⟩
  | some id =>
    simp only []
    by_cases hr : b.bes[id]!.removed = true
    · simp only [hr, ite_true]; left; exact ⟨hPh, hUw⟩
    · simp only [hr, ite_false]
      exact step_tick n a b l done rest w id hl AI MV hPh hU hwr (by simpa using hr)

theorem tbBody_yield (n w kept) (b : St) : ∃ k', ((tbBody n w kept).run b).1 = ForInStep.yield k' := by
  rw [tbBody_run]
  cases hwr : b.wr[w]! with
  | none => exact ⟨_, rfl⟩
  | some id =>
    simp only []
    by_cases hr : b.bes[id]!.removed = true
    · simp only [hr, ite_true]; exact ⟨_, rfl⟩
    · simp only [hr, ite_false]; exact ⟨_, rfl⟩

theorem pres_tbBody (n w kept) : Pres Frame (tbBody n w kept) := by
  have T := frameTickOK
  unfold tbBody
  refine pres_bind T.trans (pres_get T.refl) fun s => ?_
  split
  · exact pres_pure T.refl _
  · split
    · exact pres_pure T.refl _
    · exact pres_bind T.trans (pres_boundTick T n _) fun _ => pres_pure T.refl _

theorem frame_loop (n : Nat) (rest kept : List Nat) (b : St) :
    Frame b ((forIn rest kept (tbBody n)).run b).2 :=
  pres_forIn_list frameTickOK.refl frameTickOK.trans rest kept (fun w k => pres_tbBody n w k) b

theorem loop_ph (n : Nat) (a : St) (l : List Nat) (AI : AInv a l) (MV : MvOK a) :
    ∀ (rest done kept : List Nat) (b : St), l = done ++ rest → Ph a b → U a done b →
      Ph a ((forIn rest kept (tbBody n)).run b).2 ∨ ((forIn rest kept (tbBody n)).run b).2.oos.isSome = true := by
  intro rest
  induction rest with
  | nil => intro done kept b _ hPh _; left; exact hPh
  | cons w rest ih =>
    intro done kept b hl hPh hU
    rw [List.forIn_cons, bindA']
    obtain ⟨k', hk⟩ := tbBody_yield n w kept b
    rw [hk]
    dsimp only
    rcases step_body n a b l done rest w kept hl AI MV hPh hU with ⟨h1, h2⟩ | hos
    · exact ih (done ++ [w]) k' _ (by rw [hl]; simp) h1 h2
    · right
      exact frame_oos (frame_loop n rest k' _) hos

end UM.Speed.X
