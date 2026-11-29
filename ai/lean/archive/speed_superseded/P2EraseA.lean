import UM.Speed.P2Split
import UM.Speed.QuietX
import UM.Speed.Frame

namespace UM.Speed.X
open UM UM.Speed

theorem chunkTail2_sqX (p : Pos) (st : BS) (old : BS) :
    Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTail2 p st old) := by
  unfold chunkTail2
  refine Sq_getS p fun z => ?_
  refine Sq_ite ?_ ?_
  · refine Sq_bind_K (fun x _ _ => x = none) (fun s hs => ⟨Sq_getBE p s trivial, ?_⟩) fun x => ?_
    · apply getBE_none; apply hs.1.1; exact (Bool.and_eq_true_iff.1 hs.2).1
    · intro s1 ⟨s, hs, hq, hx⟩
      subst hx
      exact Qx.refl s1
  · exact Sq_pure _ _

theorem chunkTailD_sqX (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (fl : Nat) (old : BS) :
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
      · refine Sq.mono ?_ (chunkTail2_sqX p st old)
        rintro s1 ⟨s, ⟨⟨h1, _⟩, _⟩, hq⟩ hy
        rw [hq.1.2.1 p]; exact h1 hy
    · refine Sq.mono ?_ (chunkTail2_sqX p st old)
      intro s hs; exact hs.1.1
  refine Sq.mono ?_ hbt
  intro s hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

theorem chunkSet_specX (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    Qx (wr t p st) ((chunkSet (n+1) site p st fl).run t).2 := by
  have ih := SQ.all n
  rw [chunkSet_eqD]
  have e0 : ∀ (f : BS → M (Option BS)), ((getS p >>= f).run t) = (f (t.world p)).run t := fun f => rfl
  rw [e0]
  by_cases h : (t.world p == st) = true
  · have h' : t.world p = st := by simpa using h
    rw [if_pos h]
    refine Qx.of_same rfl rfl ?_ rfl
    show t.world = updFun t.world p st
    funext q; by_cases hq : q = p
    · subst hq; simp [updFun, h']
    · simp [updFun, hq]
  · rw [if_neg h]
    show Qx (wr t p st) ((chunkRest n site p st fl (t.world p)
      ).run { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }).2
    rw [chunkRest_eq n site p st fl _ hb]
    have hT : Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTailD n p st fl (t.world p)) :=
      chunkTailD_sqX n ih p st fl _
    have hs : Sq (fun s => st.hasBE = true → s.beAt p = none)
        (if (((t.world p).btype != st.btype) && (bit fl 1 || bit fl 64)) = true then
            (affectRemoval n (t.world p) p (bit fl 64) >>= fun _ => chunkTailD n p st fl (t.world p))
          else chunkTailD n p st fl (t.world p)) :=
      Sq_ite (Sq_bind (Sq_true (ih.affectRemoval _ _ _))
        (fun _ => Sq.mono (fun s1 ⟨s, hs, hq⟩ hy => by rw [hq.1.2.1 p]; exact hs.1 hy) hT))
        (Sq.mono (fun s hs => hs.1) hT)
    have := hs { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log } (fun hy => hbe hy)
    exact (Qx.of_same (a := wr t p st) (b := { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }) rfl rfl rfl rfl).trans this

theorem setBlockRest_sqX (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (flags : Nat) (limit : Int) (r : Option BS) :
    Sq (fun _ => True) (setBlockRest n p st flags limit r) := by
  unfold setBlockRest
  split
  · exact Sq_pure _ _
  · rename_i old
    refine Sq_true (Sq0_bind (Sq0_getS p) fun y => ?_)
    sq0

theorem setBlock_specX (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    ((setBlock n site p st fl lim).run t).2.oos.isSome = true ∨
      Qx (wr t p st) ((setBlock n site p st fl lim).run t).2 := by
  cases n with
  | zero =>
    left
    rw [setBlock.eq_1]
    exact outOfFuel_oos (α := Bool) t
  | succ n =>
  rw [setBlock_eq]
  cases n with
  | zero =>
    left
    rw [chunkSet.eq_1]
    show ((setBlockRest 0 p st fl lim none).run ((outOfFuel : M (Option BS)).run t).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) t
  | succ m =>
    right
    have h1 := chunkSet_specX m site p st fl t hb hbe
    have h2 := setBlockRest_sqX (m+1) (SQ.all _) p st fl lim ((chunkSet (m+1) site p st fl).run t).1
      ((chunkSet (m+1) site p st fl).run t).2 trivial
    exact h1.trans h2

end UM.Speed.X
