import UM.Speed.P2RetR2
import UM.Speed.P2RetAV

namespace UM.Speed.Ret
open UM UM.Speed

/-- cell-wise relation to the start: quiet, or emptied (cell `p` excepted). -/
def Rl (p : Pos) (a b : St) : Prop :=
  ∀ q, q ≠ p → (CR (a.world q) (b.world q) ∧ a.beAt q = b.beAt q) ∨ (b.world q = .air ∧ b.beAt q = none)

theorem Rl.trans {p : Pos} {a b c : St} (h1 : Rl p a b) (h2 : Rl p b c) : Rl p a c := by
  intro q hq
  rcases h1 q hq with ⟨c1, e1⟩ | ⟨w1, n1⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2⟩
    · exact Or.inl ⟨CR_trans c1 c2, e1.trans e2⟩
    · exact Or.inr ⟨w2, n2⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [w1] at c2; exact CR_air_l c2
      · rw [← e2]; exact n1
    · exact Or.inr ⟨w2, n2⟩

theorem Rl.of_qx (p : Pos) {a b : St} (h : X.Qx a b) : Rl p a b :=
  fun q _ => Or.inl ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩

theorem Rl.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) : Rl p a b := by
  intro q hq
  by_cases hqx : q = x
  · subst hqx; exact Or.inr ⟨h.2.1, h.2.2.1⟩
  · exact Or.inl (h.1 q hqx)

theorem Fin.gs {x : Pos} {a b : St} (h : Fin x a b) (ha : GS a) : GS b := by
  refine ⟨?_, ?_, h.2.2.2.sz ha.sz, h.2.2.2.mo ha.mo⟩
  · intro q be hq
    by_cases hqx : q = x
    · subst hqx; rw [h.2.2.1] at hq; cases hq
    · rw [← (h.1 q hqx).2] at hq; exact ha.gp q be hq
  · intro q hq
    by_cases hqx : q = x
    · subst hqx; exact absurd h.2.2.1 hq
    · rw [← (h.1 q hqx).2] at hq
      rw [← CR_isMoving (h.1 q hqx).1]; exact ha.gm q hq

theorem cr_piston_hasBE {sticky : Bool} {d : Dir} {e : Bool} {y : BS} (h : CR (BS.piston sticky d e) y) :
    y.hasBE = false := by
  rcases h with rfl | ⟨e1, c⟩ | ⟨-, rfl⟩
  · rfl
  · cases sticky <;> simp [BS.btype] at e1 c <;> rcases c with c | c | c <;> rw [c] at e1 <;> simp at e1
  · rfl

theorem r1_spec (n : Nat) (dir : Dir) (p : Pos) (s : St) (hgs : GS s) :
    let t1 := ((retA n dir p).run s).2
    t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1 ∨ X.Qx s t1 ∨ Fin (p.rel dir) s t1 := by
  intro t1
  have e : t1 = ((match ((getBE (p.rel dir)).run s).1 with
        | some id => beFinalTick n id
        | none => pure () : M Unit).run ((getBE (p.rel dir)).run s).2).2 := rfl
  rw [e]
  obtain ⟨o, s', hG⟩ : ∃ o s', (getBE (p.rel dir)).run s = (o, s') := ⟨_, _, rfl⟩
  rw [hG]
  cases o with
  | none =>
    right; right; left
    have := X.Sq_getBE (p.rel dir) s trivial
    rw [hG] at this
    exact this
  | some id =>
    have hs := getBE_run_some (p.rel dir) s id (by rw [hG])
    rw [hG] at hs
    obtain ⟨hm, hl, hs'⟩ := hs
    rw [hs']
    cases n with
    | zero =>
      left
      show ((beFinalTick 0 id).run s).2.oos.isSome = true
      rw [beFinalTick.eq_1]; exact outOfFuel_oos (α := Unit) s
    | succ k =>
      rcases ft_spec k s id (p.rel dir) hgs hm hl with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left; rw [h]; exact X.Qx.refl s
      · exact Or.inr (Or.inr (Or.inr h))


structure Pre (sticky : Bool) (dir : Dir) (p : Pos) (s t : St) : Prop where
  gs : GS t
  rl : Rl p s t
  kp : ∀ q, q ≠ p → q ≠ p.rel dir → CR (s.world q) (t.world q) ∧ s.beAt q = t.beAt q
  wp : t.world p = .moving sticky dir
  bp : ∃ be, t.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true

theorem rel_ne_self' (p : Pos) (d : Dir) : p.rel d ≠ p := by
  intro h
  have := rel_ne_self p d 1 (by decide)
  exact this (by simpa [Pos.rel] using h)

theorem prefix_spec (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hst : s.world p = BS.piston sticky dir e) :
    let t1 := ((retA n dir p).run s).2
    let t2 := ((retP2a n sticky dir p).run t1).2
    let t3 := ((retP2b sticky dir p b1).run t2).2
    let t4 := ((retP3 n sticky dir p).run t3).2
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ Pre sticky dir p s t4 := by
  intro t1 t2 t3 t4
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  have h1 : (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨
      (GS t1 ∧ Rl p s t1 ∧ (∀ q, q ≠ p → q ≠ p.rel dir → CR (s.world q) (t1.world q) ∧ s.beAt q = t1.beAt q) ∧
        CR (s.world p) (t1.world p)) := by
    rcases r1_spec n dir p s hgs with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · right
      refine ⟨(Qy.of_Qx (p.rel dir) h).gs hgs, Rl.of_qx p h, fun q _ _ => ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩, h.1.2.2 p⟩
    · right
      exact ⟨h.gs hgs, Rl.of_fin hcp h, fun q _ hq => h.1 q hq, (h.1 p (Ne.symm hcp |> fun h' => by exact fun hh => hcp hh.symm)).1⟩
  rcases h1 with h1 | ⟨hgs1, hrl1, hk1, hcr1⟩
  · exact Or.inl h1
  have hb : (t1.world p).hasBE = false := by rw [hst] at hcr1; exact cr_piston_hasBE hcr1
  have hr2 : t2.oos.isSome = true ∨ (GS t3 ∧ t3.world = t2.world ∧ t3.world p = BS.moving sticky dir ∧
      (∀ q, q ≠ p → CR (t1.world q) (t3.world q) ∧ t1.beAt q = t3.beAt q) ∧
      t3.beAt p = some (newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true)) :=
    r2_spec n sticky dir p b1 t1 hgs1 hb
  rcases hr2 with h2 | ⟨hgs3, hw3, hwp3, hcr3, hbp3⟩
  · exact Or.inr (Or.inl h2)
  right; right
  have hq34 : X.Qx t3 t4 := by
    have := X.Sq0_bind (m := updateNeighborsAt n p .moving)
      (f := fun _ => updateNeighbourShapes n (BS.moving sticky dir) p 2 512)
      ((X.SQ.all n).updateNeighborsAt p .moving) (fun _ => (X.SQ.all n).updateNeighbourShapes _ _ _ _) t3 trivial
    exact this
  have hgs4 : GS t4 := (Qy.of_Qx (p.rel dir) hq34).gs hgs3
  refine ⟨hgs4, ?_, ?_, ?_, ?_⟩
  · refine Rl.trans hrl1 (Rl.trans (fun q hq => Or.inl ⟨(hcr3 q hq).1, (hcr3 q hq).2⟩) (Rl.of_qx p hq34))
  · intro q hq hqc
    obtain ⟨a1, a2⟩ := hk1 q hq hqc
    obtain ⟨b1', b2⟩ := hcr3 q hq
    exact ⟨CR_trans a1 (CR_trans b1' (hq34.1.2.2 q)), a2.trans (b2.trans (hq34.1.2.1 q).symm)⟩
  · have := hq34.1.2.2 p
    rw [hwp3] at this
    exact X.CR_from_moving this rfl
  · refine ⟨newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true, ?_, rfl, rfl⟩
    rw [hq34.1.2.1 p]; exact hbp3


theorem prefix_spec' (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hst : s.world p = BS.piston sticky dir e) (t1 t2 t3 t4 : St)
    (h1 : t1 = ((retA n dir p).run s).2) (h2 : t2 = ((retP2a n sticky dir p).run t1).2)
    (h3 : t3 = ((retP2b sticky dir p b1).run t2).2) (h4 : t4 = ((retP3 n sticky dir p).run t3).2) :
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ Pre sticky dir p s t4 := by
  subst h1 h2 h3 h4
  exact prefix_spec n sticky dir e p b1 s hgs hst

end UM.Speed.Ret
