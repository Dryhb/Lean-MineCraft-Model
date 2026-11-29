import UM.Speed.P2EraseE

namespace UM.Speed.X
open UM UM.Speed

theorem rel_inj {x y : Pos} {d : Dir} (h : x.rel d = y.rel d) : x = y := by
  cases x; cases y; cases d <;> simp [Pos.rel, Dir.step] at h <;> simp [h] <;> omega

theorem pushed_hasBE {b : BS} (h : Pushed b = true) : b.hasBE = false := by
  cases b <;> simp_all [Pushed, BS.hasBE]

theorem hasBE_moving {b : BS} : b.hasBE = b.isMoving := by
  cases b <;> rfl

theorem beAt_none_of_nonBE {t : St} (hL : LiveMv t) {q : Pos} (h : (t.world q).hasBE = false) : t.beAt q = none := by
  cases hb : t.beAt q with
  | none => rfl
  | some b =>
    have := hL q (by rw [hb]; simp)
    rw [← hasBE_moving] at this
    rw [this] at h; cases h

theorem resolve_arm (s : St) (p : Pos) (d : Dir) (r : RSt) (h : resolve s p d true = some (true, r))
    (hD : r.toDestroy = []) : (s.world (p.rel d)).hasBE = false := by
  unfold resolve at h
  dsimp only at h
  simp only [RCtx.mk', ↓reduceIte] at h
  by_cases hp : (!s.isPushable (s.get (p.rel d)) (p.rel d) d false d) = true
  · rw [if_pos hp] at h
    split at h
    · simp at h
      rw [← h] at hD
      simp at hD
    · simp at h
  · have hp' : s.isPushable (s.get (p.rel d)) (p.rel d) d false d = true := by simpa using hp
    by_cases hair : (s.get (p.rel d)).isAir = true
    · have := isAir_eq _ hair
      show (s.get (p.rel d)).hasBE = false
      rw [this]; rfl
    · have hn : (s.get (p.rel d)).isAir = false := by simpa using hair
      have := pushed_of_pushable s _ _ _ _ _ hn hp'
      exact pushed_hasBE this


theorem sortInsert_mem {α} (key : α → Nat × Nat) (a : α) (l : List α) (x : α)
    (h : x ∈ sortByKey.insert key a l) : x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [sortByKey.insert] at h; exact Or.inl h
  | cons b bs ih =>
    unfold sortByKey.insert at h
    split at h
    · simp at h; rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · simp at h; rcases h with h | h
      · exact Or.inr (by simp [h])
      · rcases ih h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')

theorem sortByKey_mem {α} (key : α → Nat × Nat) (l : List α) (x : α) (h : x ∈ sortByKey key l) : x ∈ l := by
  induction l with
  | nil => simp [sortByKey] at h
  | cons a as ih =>
    unfold sortByKey at h
    rcases sortInsert_mem key a _ x h with h' | h'
    · exact h' ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h')

theorem hmIterOrder_mem {β} (entries : List (Pos × β)) (removed : List Pos) (order : List (Pos × β))
    (h : hmIterOrder entries removed = some order) : ∀ x ∈ order, x ∈ entries ∧ x.1 ∉ removed := by
  unfold hmIterOrder at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have := sortByKey_mem _ _ _ he
    rw [List.mem_filter] at this
    obtain ⟨h1, h2⟩ := this
    refine ⟨(List.of_mem_zip h1).1, ?_⟩
    simpa using h2


theorem entries_facts (toPush : List Pos) (f : Pos → BS) (pd : Dir) (hnd : toPush.Nodup) :
    ((toPush.zip (toPush.map f)).reverse.map (fun x => x.1.rel pd)).Nodup ∧
    ∀ x ∈ (toPush.zip (toPush.map f)).reverse, x.1 ∈ toPush := by
  have hm : (toPush.zip (toPush.map f)).map Prod.fst = toPush := by
    rw [List.map_fst_zip]; simp
  refine ⟨?_, ?_⟩
  · have h2 : (toPush.zip (toPush.map f)).map (fun x => x.1.rel pd) = toPush.map (fun q => q.rel pd) := by
      have := congrArg (List.map (fun q : Pos => q.rel pd)) hm
      rw [List.map_map] at this; exact this
    rw [List.map_reverse, h2]
    exact (List.reverse_perm _).nodup_iff.2 (List.Pairwise.map (fun q : Pos => q.rel pd) (fun a b hab h => hab (rel_inj h)) hnd)
  · intro x hx
    rw [List.mem_reverse] at hx
    exact (List.of_mem_zip hx).1

end UM.Speed.X
