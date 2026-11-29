/-
  UM.Speed.P2KRetC : Rv (relation to the start, vanishing cells weight-neutral), KeepK, PreK, and the
  retraction prefix with the bookkeeping for the class accounting.
-/
import UM.Speed.P2KRetB

namespace UM.Speed.Ret
open UM UM.Speed

/-- a mapped live block entity carries a level (true for every reachable state). -/
def HasLv (s : St) : Prop :=
  ∀ p id, s.beMap p = some id → s.bes[id]!.removed = false → s.bes[id]!.hasLevel = true

theorem act_of_beAt {s : St} (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) {c : Pos} {b : BE}
    (h : s.beAt c = some b) : b.hasLevel = true ∧ b.progressO < 2 := by
  obtain ⟨j, hm, hl, hb⟩ := beAt_some_live s c b h
  have hj := hgs.sz c j hm
  have := hLow j hj hl
  rw [← hb]
  exact ⟨hLv c j hm hl, by omega⟩

theorem nw_of_src {s : St} {c : Pos} {b : BE} (h : s.beAt c = some b) (hs : b.source = true) : NW s.view c := by
  intro s' f' b' _ hb
  have : s.view.be c = some b.v := by simp [St.view, h]
  rw [this] at hb
  cases hb
  left; exact hs

theorem nw_of_beAt_none {s : St} {c : Pos} (h : s.beAt c = none) : NW s.view c :=
  NW_none (by simp [St.view, h])

theorem getBE_run_none (c : Pos) (s : St) (h : ((getBE c).run s).1 = none) : s.beAt c = none := by
  unfold getBE at h
  rw [X.getA'] at h
  cases hm : s.beMap c with
  | none => unfold St.beAt; simp [hm]
  | some j =>
    simp only [hm] at h
    by_cases hr : s.bes[j]!.removed = true
    · unfold St.beAt; simp [hm, hr]
    · simp [hr] at h

theorem nw_fwd {a b : St} {q : Pos} (hc : CR (a.world q) (b.world q)) (he : a.beAt q = b.beAt q)
    (h : NW a.view q) : NW b.view q := by
  intro s f b' hw hb
  have hx : a.view.world q = .moving s f := by
    have := CR_moving hc (by show (b.world q).isMoving = true; rw [show b.world q = .moving s f from hw]; rfl)
    rw [show b.world q = .moving s f from hw] at this; exact this
  exact h s f b' hx (by simp only [St.view] at hb ⊢; rw [he]; exact hb)

theorem nw_bwd {a b : St} {q : Pos} (hc : CR (a.world q) (b.world q)) (he : a.beAt q = b.beAt q)
    (h : NW b.view q) : NW a.view q := by
  intro s f b' hw hb
  have hx : b.view.world q = .moving s f := by
    have := X.CR_from_moving hc (by show (a.world q).isMoving = true; rw [show a.world q = .moving s f from hw]; rfl)
    show b.world q = _
    rw [this]; exact hw
  exact h s f b' hx (by simp only [St.view] at hb ⊢; rw [← he]; exact hb)

/-- cell-wise relation to the start: quiet, or emptied by a weight-neutral removal (cell `p` excepted). -/
def Rv (p : Pos) (a b : St) : Prop :=
  ∀ q, q ≠ p → (CR (a.world q) (b.world q) ∧ a.beAt q = b.beAt q) ∨
    (b.world q = .air ∧ b.beAt q = none ∧ NW a.view q)

theorem Rv.trans {p : Pos} {a b c : St} (h1 : Rv p a b) (h2 : Rv p b c) : Rv p a c := by
  intro q hq
  rcases h1 q hq with ⟨c1, e1⟩ | ⟨w1, n1, v1⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2, v2⟩
    · exact Or.inl ⟨CR_trans c1 c2, e1.trans e2⟩
    · exact Or.inr ⟨w2, n2, nw_bwd c1 e1 v2⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2, v2⟩
    · refine Or.inr ⟨?_, ?_, v1⟩
      · rw [w1] at c2; exact CR_air_l c2
      · rw [← e2]; exact n1
    · exact Or.inr ⟨w2, n2, v1⟩

theorem Rv.of_qx (p : Pos) {a b : St} (h : X.Qx a b) : Rv p a b :=
  fun q _ => Or.inl ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩

theorem Rv.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) (hnw : NW a.view x) : Rv p a b := by
  intro q hq
  by_cases hqx : q = x
  · subst hqx; exact Or.inr ⟨h.2.1, h.2.2.1, hnw⟩
  · exact Or.inl (h.1 q hqx)

/-- what a step keeps of the piston cell. -/
def KeepK (p : Pos) (a b : St) : Prop := Rv p a b ∧ b.world p = a.world p ∧ b.beAt p = a.beAt p

theorem KeepK.refl (p : Pos) (a : St) : KeepK p a a :=
  ⟨fun _ _ => Or.inl ⟨CR_refl _, rfl⟩, rfl, rfl⟩

theorem KeepK.trans {p : Pos} {a b c : St} (h1 : KeepK p a b) (h2 : KeepK p b c) : KeepK p a c :=
  ⟨Rv.trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem KeepK.of_qx {p : Pos} {a b : St} (h : X.Qx a b) (hm : (a.world p).isMoving = true) : KeepK p a b :=
  ⟨Rv.of_qx p h, X.CR_from_moving (h.1.2.2 p) hm, h.1.2.1 p⟩

theorem KeepK.of_qs {p : Pos} {a b : St} (h : Qs a b) (hm : (a.world p).isMoving = true) : KeepK p a b :=
  ⟨fun q _ => Or.inl ⟨h.2.2 q, (h.2.1 q).symm⟩, X.CR_from_moving (h.2.2 p) hm, h.2.1 p⟩

theorem KeepK.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) (hnw : NW a.view x)
    (hm : (a.world p).isMoving = true) : KeepK p a b :=
  ⟨Rv.of_fin hx h hnw, X.CR_from_moving (h.1 p (Ne.symm hx)).1 hm, (h.1 p (Ne.symm hx)).2.symm⟩

structure PreK (sticky : Bool) (dir : Dir) (p : Pos) (s t : St) : Prop where
  pre : Pre sticky dir p s t
  rv : Rv p s t
  bpk : ∃ be, t.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true ∧
    be.moved.btype = (BS.piston sticky dir false).btype
  nwf : NW s.view (p.rel dir)

theorem r1_specK (n : Nat) (dir : Dir) (p : Pos) (s : St) (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) :
    let t1 := ((retA n dir p).run s).2
    t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1 ∨ (X.Qx s t1 ∧ NW s.view (p.rel dir)) ∨
      (Fin (p.rel dir) s t1 ∧ NW s.view (p.rel dir)) := by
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
    exact ⟨this, nw_of_beAt_none (getBE_run_none _ s (by rw [hG]))⟩
  | some id =>
    have hs := getBE_run_some (p.rel dir) s id (by rw [hG])
    rw [hG] at hs
    obtain ⟨hm, hl, hs'⟩ := hs
    rw [hs']
    have hba := beAt_of_live s _ id hm hl
    cases n with
    | zero =>
      left
      show ((beFinalTick 0 id).run s).2.oos.isSome = true
      rw [beFinalTick.eq_1]; exact outOfFuel_oos (α := Unit) s
    | succ k =>
      rcases ft_specK k s id (p.rel dir) hgs hm hl (act_of_beAt hgs hLow hLv hba) with h | h | ⟨h, hsrc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; right; exact ⟨h, nw_of_src hba hsrc⟩

theorem prefix_specK (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) (hst : s.world p = BS.piston sticky dir e) :
    let t1 := ((retA n dir p).run s).2
    let t2 := ((retP2a n sticky dir p).run t1).2
    let t3 := ((retP2b sticky dir p b1).run t2).2
    let t4 := ((retP3 n sticky dir p).run t3).2
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ PreK sticky dir p s t4 := by
  intro t1 t2 t3 t4
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  have h1 : (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨
      (GS t1 ∧ Rv p s t1 ∧ (∀ q, q ≠ p → q ≠ p.rel dir → CR (s.world q) (t1.world q) ∧ s.beAt q = t1.beAt q) ∧
        CR (s.world p) (t1.world p) ∧ NW s.view (p.rel dir)) := by
    rcases r1_specK n dir p s hgs hLow hLv with h | h | ⟨h, hnw⟩ | ⟨h, hnw⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · right
      refine ⟨(Qy.of_Qx (p.rel dir) h).gs hgs, Rv.of_qx p h, fun q _ _ => ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩, h.1.2.2 p, hnw⟩
    · right
      exact ⟨h.gs hgs, Rv.of_fin hcp h hnw, fun q _ hq => h.1 q hq, (h.1 p (Ne.symm hcp |> fun h' => by exact fun hh => hcp hh.symm)).1, hnw⟩
  rcases h1 with h1 | ⟨hgs1, hrl1, hk1, hcr1, hnw1⟩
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
  have hrv : Rv p s t4 :=
    Rv.trans hrl1 (Rv.trans (fun q hq => Or.inl ⟨(hcr3 q hq).1, (hcr3 q hq).2⟩) (Rv.of_qx p hq34))
  have hpre : Pre sticky dir p s t4 := by
    refine ⟨hgs4, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases hrv q hq with h | ⟨w, n, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, n⟩
    · intro q hq hqc
      obtain ⟨a1, a2⟩ := hk1 q hq hqc
      obtain ⟨b1', b2⟩ := hcr3 q hq
      exact ⟨CR_trans a1 (CR_trans b1' (hq34.1.2.2 q)), a2.trans (b2.trans (hq34.1.2.1 q).symm)⟩
    · have := hq34.1.2.2 p
      rw [hwp3] at this
      exact X.CR_from_moving this rfl
    · refine ⟨newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true, ?_, rfl, rfl⟩
      rw [hq34.1.2.1 p]; exact hbp3
  refine ⟨hpre, hrv, ⟨newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true, ?_, rfl, rfl, ?_⟩, hnw1⟩
  · rw [hq34.1.2.1 p]; exact hbp3
  · cases sticky <;> rfl

theorem prefix_specK' (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) (hst : s.world p = BS.piston sticky dir e) (t1 t2 t3 t4 : St)
    (h1 : t1 = ((retA n dir p).run s).2) (h2 : t2 = ((retP2a n sticky dir p).run t1).2)
    (h3 : t3 = ((retP2b sticky dir p b1).run t2).2) (h4 : t4 = ((retP3 n sticky dir p).run t3).2) :
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ PreK sticky dir p s t4 := by
  subst h1 h2 h3 h4
  exact prefix_specK n sticky dir e p b1 s hgs hLow hLv hst

end UM.Speed.Ret
