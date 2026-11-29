import UM.Speed.P2EraseF

namespace UM.Speed.X
open UM UM.Speed

theorem ok_push (n : Nat) (site : Site) (dest : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool) {I a : St}
    (hok : Ok I a) (hw : (I.world dest).hasBE = false) (hb : I.beAt dest = none) :
    Ok ((pushIdeal dest cached moved dir ext src).run I).2 ((pushReal n site dest cached moved dir ext src).run a).2 := by
  rcases hok with ho | hq
  · exact Or.inl (pushReal_om _ _ _ _ _ _ _ _ a ho)
  · rcases pushStep n site dest cached moved dir ext src hq hw hb with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem mbRest_main (n : Nat) (p : Pos) (dir : Dir) (sticky ext : Bool) (t1 : St) (r : RSt)
    (hL : LiveMv t1) (hres : resolve t1 p dir ext = some (true, r)) :
    Ok ((mbCore p dir sticky ext r).run t1).2 ((mbRest n p dir sticky ext).run t1).2 ∧
    ((mbRest n p dir sticky ext).run t1).1 = ((mbCore p dir sticky ext r).run t1).1 ∧
    (((mbCore p dir sticky ext r).run t1).1 = false → ((mbRest n p dir sticky ext).run t1).2.oos.isSome = true) := by
  obtain ⟨hD, hnd, -, hP, -, hcl⟩ := resolve_facts t1 p dir ext r hres
  obtain ⟨hnd', hmem⟩ := entries_facts r.toPush t1.get (if ext then dir else dir.opp) hnd
  have hcond : ∀ x ∈ (r.toPush.zip (r.toPush.map t1.get)).reverse,
      (t1.world (x.1.rel (if ext then dir else dir.opp))).hasBE = false ∧
      t1.beAt (x.1.rel (if ext then dir else dir.opp)) = none := by
    intro x hx
    have h0 : (t1.world (x.1.rel (if ext then dir else dir.opp))).hasBE = false := by
      rcases hcl x.1 (hmem x hx) with h | h
      · exact pushed_hasBE (hP _ h).1
      · show (t1.get _).hasBE = false
        rw [h]; rfl
    exact ⟨h0, beAt_none_of_nonBE hL h0⟩
  have hworld : ∀ x ∈ (r.toPush.zip (r.toPush.map t1.get)), (t1.world x.1).hasBE = false := by
    intro x hx
    exact pushed_hasBE (hP x.1 (List.of_mem_zip hx).1).1
  cases ext
  · rw [mbRest_false n p dir sticky t1 r hres hD, mbCore_false p dir sticky t1 r]
    obtain ⟨k1, k2, k3, k4⟩ := loop2_sim n dir (dir.opp) false (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) t1 t1
      hnd' hcond (Or.inr (QB.refl t1))
    rw [k2]
    refine mbEnd_spec n p dir false _ r.toPush [] _ _ _ _ (fun order ho x hx => ?_) k1
    obtain ⟨hx1, hx2⟩ := hmIterOrder_mem _ _ _ ho x hx
    rw [k3] at hx2
    rw [(k4 x.1 (by simpa using hx2)).1]
    exact hworld x hx1
  · rw [mbRest_true n p dir sticky t1 r hres hD, mbCore_true p dir sticky t1 r]
    obtain ⟨k1, k2, k3, k4⟩ := loop2_sim n dir dir true (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) t1 t1
      hnd' hcond (Or.inr (QB.refl t1))
    have harm : (t1.world (p.rel dir)).hasBE = false := resolve_arm t1 p dir r hres hD
    have harm_nd : p.rel dir ∉ (r.toPush.zip (r.toPush.map t1.get)).reverse.map (fun x => x.1.rel dir) := by
      intro h
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      exact (hP x.1 (hmem x hx)).2 (rel_inj hxe)
    have hk := k4 _ harm_nd
    have ok4 := ok_push n .headMoving (p.rel dir) (BS.moving sticky dir) (BS.head sticky dir false) dir true true k1
      (by rw [hk.1]; exact harm) (hk.2 (beAt_none_of_nonBE hL harm))
    rw [k2]
    refine mbEnd_spec n p dir true _ r.toPush [] _ _ _ _ (fun order ho x hx => ?_) ok4
    obtain ⟨hx1, hx2⟩ := hmIterOrder_mem _ _ _ ho x hx
    rw [k3] at hx2
    simp only [List.nil_append, List.mem_append, List.mem_singleton, not_or] at hx2
    rw [pushIdeal_world]
    simp only [updFun, hx2.2, ↓reduceIte]
    rw [(k4 x.1 hx2.1).1]
    exact hworld x hx1

end UM.Speed.X
