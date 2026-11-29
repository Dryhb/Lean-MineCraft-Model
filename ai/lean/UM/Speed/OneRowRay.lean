/-
  UM.Speed.OneRowRay : in a one-row world (every cell that is not air / head / moving lies on the line through the
  piston p along its facing dir), every block a resolve of p moves lies on the FACING RAY p + (k+1)·dir, k ≥ 0
  (slime allowed) [P] `oneRow_ray`.
  So in a one-row machine a forward-facing pusher only moves blocks ahead of it, and a backward-facing puller only
  moves blocks behind it (on its facing side): the "push by a lower rank / pull by a higher rank" part of the
  one-row bridge, event by event.
-/
import UM.Speed.Entry

namespace UM.Speed
open UM

def Solid (b : BS) : Prop := b.isAir = false ∧ (∀ a f sh, b ≠ .head a f sh) ∧ ∀ a f, b ≠ .moving a f

theorem pushable_solid {s : St} {st : BS} {q : Pos} {pd : Dir} {ad : Bool} {conn : Dir}
    (h : s.isPushable st q pd ad conn = true) (ha : st.isAir = false) : Solid st := by
  refine ⟨ha, ?_, ?_⟩
  · intro a f sh e; subst e; simp [St.isPushable, BS.isAir, BS.unbreakable, BS.pushReaction] at h
  · intro a f e; subst e; simp [St.isPushable, BS.isAir, BS.unbreakable] at h

def RayC (p : Pos) (dir : Dir) (q : Pos) : Prop := ∃ k : Nat, q = p.rel dir ((k : Int) + 1)
def RayL (p : Pos) (dir : Dir) (l : List Pos) : Prop := ∀ q ∈ l, RayC p dir q

theorem rayL_append {p : Pos} {dir : Dir} {l m : List Pos} (h1 : RayL p dir l) (h2 : RayL p dir m) :
    RayL p dir (l ++ m) := fun q hq => (List.mem_append.1 hq).elim (h1 q) (h2 q)

theorem perp_off (p : Pos) (dir d : Dir) (k : Int) (hd : d.axis ≠ dir.axis) :
    ∀ j : Int, (p.rel dir k).rel d ≠ p.rel dir j := by
  intro j hj
  cases dir <;> cases d <;> simp_all [Pos.rel, Dir.step, Dir.axis, Pos.mk.injEq] <;> omega

theorem pd_axis (dir : Dir) (e : Bool) : (RCtx.mk' p dir e).pushDir.axis = dir.axis := by
  cases e <;> cases dir <;> rfl

theorem chain_ne (s : St) (c : RCtx) (size : Nat) (start : Pos) : ∀ k ns bc0 bc,
    stickyChain s c size start k ns bc0 = some (some bc) →
    ∀ i, bc0 ≤ i → i < bc → start.rel c.pushDir.opp (i : Int) ≠ c.pistonPos := by
  intro k
  induction k with
  | zero => intro ns bc0 bc h; simp [stickyChain] at h
  | succ k ih =>
    intro ns bc0 bc h i h1 h2
    rw [stickyChain.eq_2] at h
    split at h
    · simp at h; omega
    · simp only at h
      split at h
      · simp at h; omega
      · split at h
        · cases h
        · rename_i hcond _
          by_cases hi : i = bc0
          · subst hi
            intro e
            apply hcond
            simp [e]
          · exact ih _ _ _ h i (by omega) h2

/-- the main induction (mutual resolver functions), for the resolve of p facing dir, extending e. -/
theorem ray_main (s : St) (p : Pos) (dir : Dir) (e : Bool)
    (hline : ∀ q, Solid (s.get q) → ∃ k : Int, q = p.rel dir k) : ∀ n,
    let c := RCtx.mk' p dir e
    (∀ r start dd b r', addBlockLine s c n r start dd = some (b, r') →
      ((∀ k : Int, start ≠ p.rel dir k) ∨ RayC p dir start) → RayL p dir r.toPush → RayL p dir r'.toPush) ∧
    (∀ r start ba i b r', forward s c n r start ba i = some (b, r') →
      (∃ j : Nat, start = p.rel dir ((j : Int) + 1) ∧ (e = false → i ≤ j + 1)) →
      RayL p dir r.toPush → RayL p dir r'.toPush) ∧
    (∀ r j last b r', branchLoop s c n r j last = some (b, r') → RayL p dir r.toPush → RayL p dir r'.toPush) ∧
    (∀ r fp b r', addBranching s c n r fp = some (b, r') → RayC p dir fp →
      RayL p dir r.toPush → RayL p dir r'.toPush) ∧
    (∀ r fp fs ds b r', dirLoop s c n r fp fs ds = some (b, r') → RayC p dir fp →
      RayL p dir r.toPush → RayL p dir r'.toPush) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [addBlockLine, forward, branchLoop, addBranching, dirLoop]
  | succ n ih =>
    obtain ⟨iA, iF, iB, iR, iD⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- addBlockLine
      intro r start dd b r' h hs hr
      rw [addBlockLine.eq_2] at h
      simp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      rename_i hair
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      rename_i hpush
      -- the start cell is solid, so on the line, so (by hs) on the ray
      have hsol : Solid (s.get start) := pushable_solid (by simpa using hpush) (by simpa using hair)
      have hray : RayC p dir start := by
        rcases hs with hs | hs
        · obtain ⟨k, hk⟩ := hline _ hsol; exact absurd hk (hs k)
        · exact hs
      obtain ⟨j, hj⟩ := hray
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      · rename_i bc hch
        refine iF _ start _ 1 b r' h ⟨j, hj, fun _ => by omega⟩ ?_
        refine rayL_append hr ?_
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
        rw [List.mem_reverse, List.mem_range] at hi
        cases e
        · -- pull: the chain goes away from the piston
          refine ⟨j + i, ?_⟩
          simp only [RCtx.mk', Bool.false_eq_true, ite_false]
          rw [show dir.opp.opp = dir by cases dir <;> rfl, hj, rel_add]; congr 1; push_cast; omega
        · -- push: the chain stops at the piston, so i ≤ j
          have hne := chain_ne s _ _ start _ _ 1 bc hch
          have hle : i ≤ j := by
            apply Classical.byContradiction; intro hgt
            have := hne (j + 1) (by omega) (by omega)
            apply this
            simp only [RCtx.mk', ite_true]
            rw [hj, rel_opp_neg, rel_add]; push_cast
            rw [show ((j : Int) + 1) + -((j : Int) + 1) = 0 by omega]; simp [Pos.rel]
          refine ⟨j - i, ?_⟩
          simp only [RCtx.mk', ite_true]
          rw [hj, rel_opp_neg, rel_add]; congr 1; push_cast; omega
    · -- forward
      intro r start ba i b r' h hs hr
      obtain ⟨j, hj, hji⟩ := hs
      rw [forward.eq_2] at h
      simp only at h
      split at h
      · exact iB _ _ _ b r' h (fun q hq => hr q (reorder_sub _ _ _ q hq))
      rename_i hidx
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      rename_i hnp
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      · -- the new cell start + i·pushDir is not the piston
        have hpos : start.rel (RCtx.mk' p dir e).pushDir (i : Int) ≠ p := by
          intro hc; apply hnp; simp only [Bool.or_eq_true, beq_iff_eq]
          exact Or.inr (by simpa [RCtx.mk'] using hc)
        cases e
        · have hle : i ≤ j := by
            apply Classical.byContradiction; intro hgt
            have : i = j + 1 := by have := hji rfl; omega
            apply hpos
            simp only [RCtx.mk', Bool.false_eq_true, ite_false]
            rw [hj, rel_opp_neg, rel_add, this]; push_cast
            rw [show ((j : Int) + 1) + -((j : Int) + 1) = 0 by omega]; simp [Pos.rel]
          refine iF _ start _ _ b r' h ⟨j, hj, fun _ => by omega⟩ (rayL_append hr ?_)
          intro q hq; rw [List.mem_singleton] at hq; subst hq
          refine ⟨j - i, ?_⟩
          simp only [RCtx.mk', Bool.false_eq_true, ite_false]
          rw [hj, rel_opp_neg, rel_add]; congr 1; push_cast; omega
        · refine iF _ start _ _ b r' h ⟨j, hj, fun h => by cases h⟩ (rayL_append hr ?_)
          intro q hq; rw [List.mem_singleton] at hq; subst hq
          refine ⟨j + i, ?_⟩
          simp only [RCtx.mk', ite_true]
          rw [hj, rel_add]; congr 1; push_cast; omega
    · -- branchLoop
      intro r j last b r' h hr
      rw [branchLoop.eq_2] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · cases h
      rename_i bp hbp
      have hbr : RayC p dir bp := hr bp (List.mem_of_getElem? hbp)
      split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact iR _ _ _ _ (by assumption) hbr hr
        · exact iB _ _ _ b r' h (iR _ _ _ _ (by assumption) hbr hr)
      · exact iB _ _ _ b r' h hr
    · -- addBranching
      intro r fp b r' h hfp hr
      rw [addBranching.eq_2] at h
      exact iD _ _ _ _ b r' h hfp hr
    · -- dirLoop: the branch cell is off the line
      intro r fp fs ds b r' h hfp hr
      cases ds with
      | nil =>
        rw [dirLoop.eq_2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      | cons d ds =>
        rw [dirLoop.eq_3] at h
        split at h
        · dsimp only at h
          rename_i hax
          have hoff : ∀ k : Int, fp.rel d ≠ p.rel dir k := by
            obtain ⟨k0, rfl⟩ := hfp
            exact perp_off p dir d _ (by rw [← pd_axis dir e]; simpa using hax)
          split at h
          · split at h
            · cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
              exact iA _ _ _ _ _ (by assumption) (Or.inl hoff) hr
            · exact iD _ _ _ _ b r' h hfp (iA _ _ _ _ _ (by assumption) (Or.inl hoff) hr)
          · exact iD _ _ _ _ b r' h hfp hr
        · exact iD _ _ _ _ b r' h hfp hr

theorem ray_loop (s : St) (p : Pos) (dir : Dir) (e : Bool)
    (hline : ∀ q, Solid (s.get q) → ∃ k : Int, q = p.rel dir k) : ∀ k r i b r',
    resolveLoop s (RCtx.mk' p dir e) k r i = some (b, r') → RayL p dir r.toPush → RayL p dir r'.toPush := by
  intro k
  induction k with
  | zero => intro r i b r' h; simp [resolveLoop] at h
  | succ k ih =>
    intro r i b r' h hr
    rw [resolveLoop.eq_2] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
    rename_i pos hpos
    have hp : RayC p dir pos := hr pos (List.mem_of_getElem? hpos)
    split at h
    · split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact (ray_main s p dir e hline _).2.2.2.1 _ _ _ _ (by assumption) hp hr
      · exact ih _ _ b r' h ((ray_main s p dir e hline _).2.2.2.1 _ _ _ _ (by assumption) hp hr)
    · exact ih _ _ b r' h hr

/-- ONE-ROW RAY LEMMA [P]: in a world where every solid cell (not air / head / moving) is on the line through p
    along dir, every block moved by a resolve of the piston at p facing dir lies on its facing ray p + (k+1)·dir. -/
theorem oneRow_ray (s : St) (p : Pos) (dir : Dir) (e : Bool) (b : Bool) (r : RSt)
    (hline : ∀ q, Solid (s.get q) → ∃ k : Int, q = p.rel dir k)
    (h : resolve s p dir e = some (b, r)) : ∀ q ∈ r.toPush, ∃ k : Nat, q = p.rel dir ((k : Int) + 1) := by
  have h0 : RayL p dir ({} : RSt).toPush := fun q hq => by simp at hq
  have tail : ∀ st, RayC p dir st →
      (match addBlockLine s (RCtx.mk' p dir e) resolverFuel {} st (RCtx.mk' p dir e).pushDir with
        | none => none
        | some (false, r) => some (false, r)
        | some (true, r) => resolveLoop s (RCtx.mk' p dir e) 64 r 0) = some (b, r) → RayL p dir r.toPush := by
    intro st hst h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (ray_main s p dir e hline _).1 _ _ _ _ _ (by assumption) (Or.inr hst) h0
    · exact ray_loop s p dir e hline _ _ _ b r h
        ((ray_main s p dir e hline _).1 _ _ _ _ _ (by assumption) (Or.inr hst) h0)
  cases e
  · simp only [resolve, Bool.false_eq_true, ite_false, Bool.false_and] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; intro q hq; simp at hq
    · exact tail _ ⟨1, by push_cast; rfl⟩ h
  · simp only [resolve, ite_true, Bool.true_and] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; intro q hq; simp at hq
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; intro q hq; simp at hq
    · exact tail _ ⟨0, by simp⟩ h

end UM.Speed
#print axioms UM.Speed.ray_main
#print axioms UM.Speed.oneRow_ray
