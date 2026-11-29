import UM.Speed.P3Core
namespace UM.Speed.X
open UM UM.Speed

/-- the write step of a landing: cell p becomes st, nothing else (apart from tickers) changes -/
def Wst (p : Pos) (st : BS) (a b : St) : Prop :=
  b.world = updFun a.world p st ∧ b.bes = a.bes ∧ b.beMap = a.beMap ∧ b.wr = a.wr

def SqW {α} (p : Pos) (st : BS) (P : St → Prop) (m : M α) : Prop :=
  ∀ s, P s → ∃ s1, Wst p st s s1 ∧ Qx s1 (m.run s).2

theorem SqW_getS {α} {p st P} (q : Pos) {f : BS → M α}
    (hf : ∀ x, SqW p st (fun s => P s ∧ s.world q = x) (f x)) : SqW p st P (getS q >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem SqW_ctx {α} {p st P} {m : M α} (F : Prop) (hF : ∀ s, P s → F) (h : F → SqW p st P m) : SqW p st P m :=
  fun s hs => h (hF s hs) s hs

theorem SqW_ite_neg {α} {p st P} {c : Prop} [Decidable c] {m1 m2 : M α} (hc : ¬ c) (h : SqW p st P m2) :
    SqW p st P (if c then m1 else m2) := by
  intro s hs; simp only [hc, ite_false]; exact h s hs

theorem SqW_write {α} {p st P} (site : Site) (old : BS) {f : Unit → M α}
    (hf : Sq (fun s1 => ∃ s, P s ∧ Wst p st s s1) (f ())) : SqW p st P (writeCell site p old st >>= f) := by
  intro s hs
  have w : Wst p st s ((writeCell site p old st).run s).2 := ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨_, w, hf _ ⟨s, hs, w⟩⟩

abbrev SqN (p : Pos) {α} (m : M α) : Prop := Sq (fun s => s.beMap p = none) m

theorem beMap_none_stable {s s1 : St} {p : Pos} (h : s.beMap p = none) (hq : Qx s s1) : s1.beMap p = none := by
  rcases hq.2.2 p with e | ⟨e, -⟩
  · rw [e, h]
  · exact e

theorem SqN_bind {p} {α β} {m : M α} {f : α → M β} (hm : SqN p m) (hf : ∀ x, SqN p (f x)) : SqN p (m >>= f) :=
  Sq_bind hm fun x => Sq.mono (fun s1 ⟨s, hs, hq⟩ => beMap_none_stable hs hq) (hf x)

theorem SqN_of0 {p} {α} {m : M α} (h : Sq0 m) : SqN p m := Sq_true h

theorem SqN_removeBE (p : Pos) : SqN p (removeBlockEntity p) := by
  intro s hs
  obtain ⟨r1, r2, r3, r4⟩ := removeBE_none p s hs
  refine ⟨⟨r2, fun q => ?_, fun q => by rw [r1]; exact CR_refl _⟩, r4, fun q => Or.inl (by rw [r3])⟩
  simp [St.beAt, r2, r3]

theorem getBE_none_run (p : Pos) (s : St) (h : s.beMap p = none) : (getBE p).run s = (none, s) := by
  unfold getBE; simp only [UM.Speed.X.getA', h]; rfl

theorem SqN_getBE_none {p} {α} {f : Option Nat → M α} (h : SqN p (f none)) : SqN p (getBE p >>= f) := by
  intro s hs
  show Qx s ((f ((getBE p).run s).1).run ((getBE p).run s).2).2
  rw [getBE_none_run p s hs]
  exact h s hs

theorem chunkG {m : Nat} (ih : SQ m) (p : Pos) (st old : BS) (fl : Nat) :
    Sq0 (getS p >>= fun y => if (y.btype != st.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m st p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old))) := by
  refine Sq_true (Sq_getS p fun y => ?_)
  split
  · exact Sq_pure _ _
  · split
    · refine Sq_bind (Sq.mono ?_ (ih.onPlace st p old (bit fl 64))) fun _ => Sq_true ?_
      · rintro s ⟨-, hy⟩
        rename_i h _
        show (s.world p).btype = st.btype
        rw [hy]; simpa using h
      · sx0
    · refine Sq_true ?_; sx0

theorem hasBE_of_nm {st : BS} (h : st.isMoving = false) : st.hasBE = false := by
  cases st <;> simp_all [BS.isMoving, BS.hasBE]

theorem chunkSet_land (m : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (hst : st.isMoving = false) :
    SqW p st (fun s => (s.world p).isMoving = true ∧ s.beMap p = none) (chunkSet (m+1) site p st fl) := by
  have ih := SQ.all m
  have hbs := hasBE_of_nm hst
  unfold chunkSet
  refine SqW_getS p fun old => ?_
  refine SqW_ctx (old.isMoving = true) (fun s hs => hs.2 ▸ hs.1.1) fun hm => ?_
  have hne : ¬ (old == st) = true := by
    intro h
    have : old = st := by simpa using h
    rw [← this, hm] at hst; cases hst
  refine SqW_ite_neg hne ?_
  refine SqW_write _ _ ?_
  dsimp only
  refine Sq.mono (P' := fun s => s.beMap p = none) ?_ ?_
  · rintro s1 ⟨s, ⟨⟨-, hb⟩, -⟩, hw⟩
    rw [hw.2.2.1]; exact hb
  have hc : (old.btype != st.btype && old.hasBE) = true := by
    have o1 : old.btype = .moving := (isMoving_btype old).1 hm
    have o2 : old.hasBE = true := by cases old <;> simp_all [BS.isMoving, BS.hasBE]
    have s1 : st.btype ≠ .moving := fun h => by
      have := (isMoving_btype st).2 h; rw [hst] at this; cases this
    simp [o1, o2]
    exact fun h => s1 h.symm
  have hG := chunkG ih p st old fl
  have hT : Sq0 (if (old.btype != st.btype && (bit fl 1 || bit fl 64)) = true then
      (affectRemoval m old p (bit fl 64) >>= fun _ => getS p >>= fun y => if (y.btype != st.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m st p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))
      else (getS p >>= fun y => if (y.btype != st.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m st p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))) := by
    split
    · exact Sq0_bind (ih.affectRemoval _ _ _) fun _ => hG
    · exact hG
  simp only [hc, hbs, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · refine SqN_getBE_none ?_
    dsimp only
    refine SqN_bind (SqN_removeBE p) fun _ => ?_
    exact SqN_of0 hT
  · refine SqN_bind (SqN_removeBE p) fun _ => ?_
    exact SqN_of0 hT

end UM.Speed.X

namespace UM.Speed.X

theorem SqW_bind0 {α β} {p st P} {m : M α} {f : α → M β} (hm : SqW p st P m) (hf : ∀ x, Sq0 (f x)) :
    SqW p st P (m >>= f) := by
  intro s hs
  obtain ⟨s1, hw, hq⟩ := hm s hs
  refine ⟨s1, hw, hq.trans ?_⟩
  exact hf _ _ trivial

theorem outOfFuel_oos {α} [Inhabited α] (s : St) : ((outOfFuel : M α).run s).2.oos.isSome = true := by
  unfold outOfFuel setOos
  show (if s.oos.isNone then { s with oos := some "fuel" } else s).oos.isSome = true
  split
  · rfl
  · rename_i h
    cases ho : s.oos with
    | none => rw [ho] at h; simp at h
    | some _ => rfl

theorem setBlock_land (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (hst : st.isMoving = false)
    (s : St) (hs : (s.world p).isMoving = true ∧ s.beMap p = none) :
    ((setBlock n site p st fl lim).run s).2.oos.isSome = true ∨
    ∃ s1, Wst p st s s1 ∧ Qx s1 ((setBlock n site p st fl lim).run s).2 := by
  have ih := fun k => SQ.all k
  match n with
  | 0 =>
    left; unfold setBlock; exact outOfFuel_oos s
  | 1 =>
    left
    have h1 : ((chunkSet 0 site p st fl).run s).2.oos.isSome = true := by
      unfold chunkSet; exact outOfFuel_oos s
    have e : ((chunkSet 0 site p st fl).run s).1 = none := by
      unfold chunkSet outOfFuel; rfl
    unfold setBlock
    rw [UM.Speed.X.bindA', e]
    exact h1
  | k+2 =>
    right
    unfold setBlock
    refine SqW_bind0 (chunkSet_land k site p st fl hst) (fun x => ?_) s hs
    have ih := SQ.all (k+1)
    split
    · exact Sq_pure _ _
    · refine Sq0_bind (Sq0_getS _) fun y => ?_
      sx0

end UM.Speed.X
