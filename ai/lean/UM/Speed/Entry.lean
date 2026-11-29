/-
  UM.Speed.Entry : the ENTRY LEMMA of the piston structure resolver (slime allowed).

  Every block a resolve moves lies on the push line through the start cell, or on a line (parallel to the push
  direction) through a side neighbour of a sticky block (slime / honey): branching only starts at sticky blocks.
  So a row (line parallel to the push direction) that is not the piston's own line is moved only if a NEIGHBOURING
  row contains slime or honey [P] (`entry_resolve`, `entry_row`).
  In a one-row world (no sticky block off the row) every moved block is on the row [P] (`entry_oneRow`).
-/
import UM.Speed.OneRow

namespace UM.Speed
open UM

section
variable (s : St) (c : RCtx)

/-- q is on the line through a parallel to the push direction. -/
def OnL (a q : Pos) : Prop := ∃ k : Int, q = a.rel c.pushDir k

def GoodE (st0 q : Pos) : Prop :=
  OnL c st0 q ∨ ∃ y, (s.get y).isSticky = true ∧ ∃ d : Dir, d.axis ≠ c.pushDir.axis ∧ OnL c (y.rel d) q

def EOK (st0 : Pos) (l : List Pos) : Prop := ∀ q ∈ l, GoodE s c st0 q
end

theorem rel_add (a : Pos) (d : Dir) (k j : Int) : (a.rel d k).rel d j = a.rel d (k + j) := by
  rcases h : d.step with ⟨dx, dy, dz⟩
  simp only [Pos.rel, h, Pos.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.add_mul, Int.add_assoc]

theorem rel_opp_neg (a : Pos) (d : Dir) (k : Int) : a.rel d.opp k = a.rel d (-k) := by
  cases d <;> simp [Pos.rel, Dir.opp, Dir.step] <;> omega

theorem onL_shift {c : RCtx} {a q : Pos} (h : OnL c a q) (k : Int) : OnL c a (q.rel c.pushDir k) := by
  obtain ⟨k0, rfl⟩ := h; exact ⟨k0 + k, rel_add _ _ _ _⟩

theorem good_shift {s : St} {c : RCtx} {st0 q : Pos} (h : GoodE s c st0 q) (k : Int) :
    GoodE s c st0 (q.rel c.pushDir k) := by
  rcases h with h | ⟨y, hy, d, hd, h⟩
  · exact Or.inl (onL_shift h k)
  · exact Or.inr ⟨y, hy, d, hd, onL_shift h k⟩

theorem good_back {s : St} {c : RCtx} {st0 q : Pos} (h : GoodE s c st0 q) (k : Int) :
    GoodE s c st0 (q.rel c.pushDir.opp k) := by
  rw [rel_opp_neg]; exact good_shift h _

theorem eok_append {s : St} {c : RCtx} {st0 : Pos} {l m : List Pos} (h1 : EOK s c st0 l) (h2 : EOK s c st0 m) :
    EOK s c st0 (l ++ m) := fun q hq => (List.mem_append.1 hq).elim (h1 q) (h2 q)

theorem reorder_sub (l : List Pos) (a b : Nat) : ∀ q ∈ reorder l a b, q ∈ l := by
  intro q hq
  unfold reorder at hq
  rcases List.mem_append.1 hq with h | h
  · rcases List.mem_append.1 h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem canStick_sticky {a b : BS} (h : canStick a b = true) : a.isSticky = true ∨ b.isSticky = true := by
  unfold canStick at h
  split at h
  · cases h
  · split at h
    · cases h
    · simpa using h

/-- the main induction over the mutual resolver functions (fuel n). -/
theorem entry_main (s : St) (c : RCtx) (st0 : Pos) : ∀ n,
    (∀ r start dir b r', addBlockLine s c n r start dir = some (b, r') → GoodE s c st0 start →
      EOK s c st0 r.toPush → EOK s c st0 r'.toPush) ∧
    (∀ r start ba i b r', forward s c n r start ba i = some (b, r') → GoodE s c st0 start →
      EOK s c st0 r.toPush → EOK s c st0 r'.toPush) ∧
    (∀ r j last b r', branchLoop s c n r j last = some (b, r') → EOK s c st0 r.toPush → EOK s c st0 r'.toPush) ∧
    (∀ r fp b r', addBranching s c n r fp = some (b, r') → (s.get fp).isSticky = true →
      EOK s c st0 r.toPush → EOK s c st0 r'.toPush) ∧
    (∀ r fp fs ds b r', dirLoop s c n r fp fs ds = some (b, r') → fs = s.get fp → (s.get fp).isSticky = true →
      EOK s c st0 r.toPush → EOK s c st0 r'.toPush) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [addBlockLine, forward, branchLoop, addBranching, dirLoop]
  | succ n ih =>
    obtain ⟨iA, iF, iB, iR, iD⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- addBlockLine
      intro r start dir b r' h hs hr
      rw [addBlockLine.eq_2] at h
      simp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      · refine iF _ start _ 1 b r' h hs ?_
        refine eok_append hr ?_
        intro q hq
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
        exact good_back hs _
    · -- forward
      intro r start ba i b r' h hs hr
      rw [forward.eq_2] at h
      simp only at h
      split at h
      · exact iB _ _ _ b r' h (fun q hq => hr q (reorder_sub _ _ _ q hq))
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      · refine iF _ start _ _ b r' h hs ?_
        refine eok_append hr ?_
        intro q hq
        rw [List.mem_singleton] at hq; subst hq
        exact good_shift hs _
    · -- branchLoop
      intro r j last b r' h hr
      rw [branchLoop.eq_2] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · cases h
      split at h
      · rename_i hst
        split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact iR _ _ _ _ (by assumption) hst hr
        · exact iB _ _ _ b r' h (iR _ _ _ _ (by assumption) hst hr)
      · exact iB _ _ _ b r' h hr
    · -- addBranching
      intro r fp b r' h hst hr
      rw [addBranching.eq_2] at h
      exact iD _ _ _ _ b r' h rfl hst hr
    · -- dirLoop
      intro r fp fs ds b r' h hfs hst hr
      cases ds with
      | nil =>
        rw [dirLoop.eq_2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      | cons d ds =>
        rw [dirLoop.eq_3] at h
        split at h
        · dsimp only at h
          split at h
          · rename_i hax hcs
            have hnp : GoodE s c st0 (fp.rel d) :=
              Or.inr ⟨fp, hst, d, by simpa using hax, ⟨0, by simp [Pos.rel]⟩⟩
            split at h
            · cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
              exact iA _ _ _ _ _ (by assumption) hnp hr
            · exact iD _ _ _ _ b r' h hfs hst (iA _ _ _ _ _ (by assumption) hnp hr)
          · exact iD _ _ _ _ b r' h hfs hst hr
        · exact iD _ _ _ _ b r' h hfs hst hr

theorem entry_loop (s : St) (c : RCtx) (st0 : Pos) : ∀ k r i b r', resolveLoop s c k r i = some (b, r') →
    EOK s c st0 r.toPush → EOK s c st0 r'.toPush := by
  intro k
  induction k with
  | zero => intro r i b r' h; simp [resolveLoop] at h
  | succ k ih =>
    intro r i b r' h hr
    rw [resolveLoop.eq_2] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
    split at h
    · rename_i hst
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact (entry_main s c st0 _).2.2.2.1 _ _ _ _ (by assumption) hst hr
      · exact ih _ _ b r' h ((entry_main s c st0 _).2.2.2.1 _ _ _ _ (by assumption) hst hr)
    · exact ih _ _ b r' h hr

/-- the addBlockLine + resolveLoop part of resolve. -/
theorem entry_tail (s : St) (c : RCtx) (st : Pos) (b : Bool) (r : RSt)
    (h : (match addBlockLine s c resolverFuel {} st c.pushDir with
      | none => none
      | some (false, r) => some (false, r)
      | some (true, r) => resolveLoop s c 64 r 0) = some (b, r)) :
    ∀ q ∈ r.toPush, GoodE s c st q := by
  have hst : GoodE s c st st := Or.inl ⟨0, by simp [Pos.rel]⟩
  have h0 : EOK s c st ({} : RSt).toPush := fun q hq => by simp at hq
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    exact (entry_main s c st _).1 _ _ _ _ _ (by assumption) hst h0
  · exact entry_loop s c st _ _ _ b r h ((entry_main s c st _).1 _ _ _ _ _ (by assumption) hst h0)

/-- ENTRY LEMMA [P]: every block moved by a resolve is on the push line through the start cell, or on a line
    (parallel to the push direction) through a side neighbour of a sticky block. -/
theorem entry_resolve (s : St) (p : Pos) (dir : Dir) (e : Bool) (b : Bool) (r : RSt)
    (h : resolve s p dir e = some (b, r)) :
    ∀ q ∈ r.toPush, GoodE s (RCtx.mk' p dir e) (if e then p.rel dir else p.rel dir 2) q := by
  cases e
  · simp only [resolve, Bool.false_eq_true, ite_false, Bool.false_and] at h ⊢
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; intro q hq; simp at hq
    · exact entry_tail s _ _ b r h
  · simp only [resolve, ite_true, Bool.true_and] at h ⊢
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; intro q hq; simp at hq
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; intro q hq; simp at hq
    · exact entry_tail s _ _ b r h

/-- ENTRY RULE for rows [P]: a block moved by a resolve that is NOT on the push line through the start cell lies in
    a row next to a sticky block (one side step away: a NEIGHBOURING row holds slime / honey). With pushes along the
    travel axis the start line is the piston's own row. -/
theorem entry_row (s : St) (p : Pos) (dir : Dir) (e : Bool) (b : Bool) (r : RSt)
    (h : resolve s p dir e = some (b, r)) (q : Pos) (hq : q ∈ r.toPush)
    (hoff : ¬ OnL (RCtx.mk' p dir e) (if e then p.rel dir else p.rel dir 2) q) :
    ∃ y, (s.get y).isSticky = true ∧
      ∃ d : Dir, d.axis ≠ (RCtx.mk' p dir e).pushDir.axis ∧ OnL (RCtx.mk' p dir e) (y.rel d) q := by
  rcases entry_resolve s p dir e b r h q hq with h1 | h1
  · exact absurd h1 hoff
  · exact h1

end UM.Speed
#print axioms UM.Speed.entry_resolve
#print axioms UM.Speed.entry_row
