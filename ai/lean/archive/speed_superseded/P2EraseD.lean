import UM.Speed.P2EraseC

namespace UM.Speed.X
open UM UM.Speed

/-- real second loop of `moveBlocks` (the body, state = (toUpdate, removed)). -/
def realB2 (n : Nat) (dir pushDir : Dir) (ext : Bool) (x : Pos × BS) (st : List BS × List Pos) :
    M (ForInStep (List BS × List Pos)) :=
  match x with
  | (pos, shape) => do
    let bs ← getS pos
    let dest := pos.rel pushDir
    let removed := st.2 ++ [dest]
    let actual := BS.moving false dir
    discard (setBlock n Site.pushMoving dest actual 324 512)
    let id ← newBE dest actual shape dir ext false
    setBlockEntity id
    let toUpdate := st.1 ++ [bs]
    pure (ForInStep.yield (toUpdate, removed))

/-- shadow loop body of `mbCore` -/
def idealB2 (dir pushDir : Dir) (ext : Bool) (x : Pos × BS) (removed : List Pos) : M (ForInStep (List Pos)) :=
  match x with
  | (pos, shape) =>
    let dest := pos.rel pushDir
    let removed := removed ++ [dest]
    do
    modify fun s => wr s dest (BS.moving false dir)
    let id ← newBE dest (BS.moving false dir) shape dir ext false
    setBlockEntity id
    pure (ForInStep.yield removed)

theorem realB2_run (n dir pushDir ext) (pos : Pos) (shape : BS) (b : List BS × List Pos) (a : St) :
    (realB2 n dir pushDir ext (pos, shape) b).run a =
      (ForInStep.yield (b.1 ++ [a.world pos], b.2 ++ [pos.rel pushDir]),
        ((pushReal n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run a).2) := rfl

theorem idealB2_run (dir pushDir ext) (pos : Pos) (shape : BS) (rm : List Pos) (I : St) :
    (idealB2 dir pushDir ext (pos, shape) rm).run I =
      (ForInStep.yield (rm ++ [pos.rel pushDir]),
        ((pushIdeal (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run I).2) := rfl

theorem realB2_om (n dir pushDir ext x b) : Pres OR (realB2 n dir pushDir ext x b) := by
  obtain ⟨pos, shape⟩ := x
  intro s
  rw [realB2_run]
  exact pushReal_om _ _ _ _ _ _ _ _ s


theorem loop2_sim (n : Nat) (dir pushDir : Dir) (ext : Bool) :
    ∀ (l : List (Pos × BS)) (b : List BS × List Pos) (I a : St),
    (l.map (fun x => x.1.rel pushDir)).Nodup →
    (∀ x ∈ l, (I.world (x.1.rel pushDir)).hasBE = false ∧ I.beAt (x.1.rel pushDir) = none) →
    Ok I a →
    Ok ((forIn l b.2 (idealB2 dir pushDir ext)).run I).2 ((forIn l b (realB2 n dir pushDir ext)).run a).2 ∧
    ((forIn l b (realB2 n dir pushDir ext)).run a).1.2 = ((forIn l b.2 (idealB2 dir pushDir ext)).run I).1 ∧
    ((forIn l b.2 (idealB2 dir pushDir ext)).run I).1 = b.2 ++ l.map (fun x => x.1.rel pushDir) ∧
    (∀ q, q ∉ l.map (fun x => x.1.rel pushDir) →
      ((forIn l b.2 (idealB2 dir pushDir ext)).run I).2.world q = I.world q ∧
      (I.beAt q = none → ((forIn l b.2 (idealB2 dir pushDir ext)).run I).2.beAt q = none)) := by
  intro l
  induction l with
  | nil =>
    intro b I a _ _ hok
    simp only [List.forIn_nil]
    exact ⟨hok, rfl, (List.append_nil _).symm, fun q _ => ⟨rfl, id⟩⟩
  | cons x l ih =>
    intro b I a hnd hc hok
    obtain ⟨pos, shape⟩ := x
    have hnd' : (l.map (fun x => x.1.rel pushDir)).Nodup ∧ pos.rel pushDir ∉ l.map (fun x => x.1.rel pushDir) := by
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact ⟨hnd.2, hnd.1⟩
    have hR : (forIn ((pos, shape) :: l) b (realB2 n dir pushDir ext)).run a =
        (forIn l (b.1 ++ [a.world pos], b.2 ++ [pos.rel pushDir]) (realB2 n dir pushDir ext)).run
          ((pushReal n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run a).2 := by
      rw [List.forIn_cons, StateT.run_bind, realB2_run]; rfl
    have hI : (forIn ((pos, shape) :: l) b.2 (idealB2 dir pushDir ext)).run I =
        (forIn l (b.2 ++ [pos.rel pushDir]) (idealB2 dir pushDir ext)).run
          ((pushIdeal (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run I).2 := by
      rw [List.forIn_cons, StateT.run_bind, idealB2_run]; rfl
    rw [hR, hI]
    obtain ⟨I', hI'⟩ : ∃ I', I' = ((pushIdeal (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run I).2 := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' = ((pushReal n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run a).2 := ⟨_, rfl⟩
    rw [← hI', ← ha']
    have hok' : Ok I' a' := by
      rcases hok with ho | hq
      · exact Or.inl (by rw [ha']; exact pushReal_om _ _ _ _ _ _ _ _ a ho)
      · have h0 := hc (pos, shape) (List.mem_cons_self ..)
        rcases pushStep n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false hq h0.1 h0.2 with h | h
        · exact Or.inl (by rw [ha']; exact h)
        · exact Or.inr (by rw [hI', ha']; exact h)
    have hw' : ∀ q, q ≠ (pos.rel pushDir) → I'.world q = I.world q := by
      intro q hq
      rw [hI', pushIdeal_world]; simp [updFun, hq]
    have hc' : ∀ y ∈ l, (I'.world (y.1.rel pushDir)).hasBE = false ∧ I'.beAt (y.1.rel pushDir) = none := by
      intro y hy
      have hne : y.1.rel pushDir ≠ (pos.rel pushDir) := fun h => hnd'.2 (h ▸ List.mem_map_of_mem hy)
      have h0 := hc y (List.mem_cons_of_mem _ hy)
      exact ⟨by rw [hw' _ hne]; exact h0.1, by rw [hI']; exact pushIdeal_beAt _ _ _ _ _ _ _ _ hne h0.2⟩
    obtain ⟨r1, r2, r3, r4⟩ := ih (b.1 ++ [a.world pos], b.2 ++ [(pos.rel pushDir)]) I' a' hnd'.1 hc' hok'
    refine ⟨r1, r2, ?_, ?_⟩
    · rw [r3]; simp
    · intro q hq
      simp only [List.map_cons, List.mem_cons, not_or] at hq
      obtain ⟨k1, k2⟩ := r4 q hq.2
      refine ⟨k1.trans (hw' q hq.1), fun h => k2 ?_⟩
      rw [hI']; exact pushIdeal_beAt _ _ _ _ _ _ _ _ hq.1 h

end UM.Speed.X
