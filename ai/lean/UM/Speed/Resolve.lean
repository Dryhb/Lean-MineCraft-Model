/-
  UM.Speed.Resolve : facts about a successful PistonStructureResolver run in this block set.
  resolve s p d e = some (true, r) ⇒ r.toDestroy = [], r.toPush Nodup, ≤ 12, every pushed cell is a
  `Pushed` block (non-air, no head, no moving piston, no extended piston) different from the piston,
  and for a non-empty push the first cell `start` is pushed.
-/
import UM.Bridge.PushLimit

namespace UM.Speed
open UM

/-- non-air blocks that the resolver can push in this block set. -/
def Pushed : BS → Bool
  | .air | .head .. | .moving .. => false
  | .piston _ _ true => false
  | _ => true

theorem pushed_of_pushable (s : St) (st : BS) (p : Pos) (d : Dir) (a : Bool) (c : Dir)
    (hn : st.isAir = false) (h : s.isPushable st p d a c = true) : Pushed st = true := by
  cases st <;> simp_all [St.isPushable, Pushed, BS.isAir, BS.unbreakable, BS.pushReaction, BS.hasBE] <;>
    first | done | (split at h <;> simp_all)

theorem pr_ne_popped (st : BS) : (st.pushReaction == .popped) = false := by
  cases st <;> simp [BS.pushReaction]

theorem beq_pos_self (p : Pos) : (p == p) = true := by
  cases p; simp [BEq.beq, instBEqPos.beq]

theorem isAir_eq (b : BS) (h : b.isAir = true) : b = .air := by
  cases b <;> simp_all [BS.isAir]

theorem rel_zero (p : Pos) (d : Dir) : p.rel d 0 = p := by
  cases p; cases d <;> simp [Pos.rel, Dir.step]

theorem rel_step (p : Pos) (d : Dir) (k : Int) : (p.rel d k).rel d 1 = p.rel d (k + 1) := by
  cases p; cases d <;> simp [Pos.rel, Dir.step] <;> omega

theorem rel_opp_step (p : Pos) (d : Dir) (k : Int) :
    (p.rel d.opp k).rel d 1 = p.rel d.opp (k - 1) := by
  cases p; cases d <;> simp [Pos.rel, Dir.step, Dir.opp] <;> omega

section
variable (s : St) (c : RCtx)

def Gd (r : RSt) : Prop :=
  r.toDestroy = [] ∧ r.toPush.Nodup ∧ ∀ q ∈ r.toPush, Pushed (s.get q) = true ∧ q ≠ c.pistonPos

def Cl (r : RSt) : Prop :=
  ∀ x ∈ r.toPush, x.rel c.pushDir ∈ r.toPush ∨ s.get (x.rel c.pushDir) = .air

def Sub (r r' : RSt) : Prop := ∀ x ∈ r.toPush, x ∈ r'.toPush

theorem Sub.refl (r : RSt) : Sub r r := fun _ h => h
theorem Sub.trans {r r' r'' : RSt} (h : Sub r r') (h' : Sub r' r'') : Sub r r'' := fun x hx => h' x (h x hx)

/-- chain facts of the backward sticky loop. -/
theorem stickyChain_ok (size : Nat) (start : Pos) :
    ∀ (k : Nat) (ns : BS) (bc b : Nat), stickyChain s c size start k ns bc = some (some b) →
      bc ≤ b ∧ ∀ i : Nat, bc ≤ i → i < b →
        Pushed (s.get (start.rel c.pushDir.opp (i : Int))) = true ∧
        start.rel c.pushDir.opp (i : Int) ≠ c.pistonPos := by
  intro k
  induction k with
  | zero => intro ns bc b h; simp [stickyChain] at h
  | succ k ih =>
    intro ns bc b h
    unfold stickyChain at h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨Nat.le_refl _, fun i h1 h2 => by omega⟩
    · rename_i hs
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨Nat.le_refl _, fun i h1 h2 => by omega⟩
      · rename_i hc
        split at h
        · simp at h
        · obtain ⟨hb, hi⟩ := ih _ _ _ h
          refine ⟨by omega, fun i h1 h2 => ?_⟩
          by_cases he : i = bc
          · subst he
            simp only [Bool.or_eq_true, not_or] at hc
            obtain ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩ := hc
            refine ⟨pushed_of_pushable _ _ _ _ _ _ (by simpa using h1') (by simpa using h3'), fun hh => ?_⟩
            simp [hh, beq_pos_self] at h4'
          · exact hi i (by omega) h2

theorem pos_ne_of_ne (p : Pos) (d : Dir) (i j : Int) (h : i ≠ j) : p.rel d i ≠ p.rel d j := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · exact rel_ne p d i j h
  · exact (rel_ne p d j i h).symm


theorem reorder_perm (l : List Pos) (a cp : Nat) (h : cp + a ≤ l.length) : (reorder l a cp).Perm l := by
  unfold reorder
  have h1 : (l.drop cp).drop (l.length - a - cp) = l.drop (l.length - a) := by
    rw [List.drop_drop]; congr 1; omega
  have e : l.take cp ++ ((l.drop cp).take (l.length - a - cp) ++ l.drop (l.length - a)) = l := by
    rw [← h1, List.take_append_drop, List.take_append_drop]
  dsimp only
  rw [List.append_assoc]
  have hp := List.Perm.append_left (l.take cp) (List.perm_append_comm (l₁ := l.drop (l.length - a))
    (l₂ := (l.drop cp).take (l.length - a - cp)))
  rw [e] at hp; exact hp

instance instLawfulBEqPosD : LawfulBEq Pos where
  eq_of_beq := fun {a b} h => posbeq a b h
  rfl := fun {a} => beq_pos_self a

theorem added_facts (r : RSt) (start : Pos) (bc : Nat)
    (hcl : Cl s c r) (hs : start ∉ r.toPush)
    (hp : ∀ i : Nat, i < bc → Pushed (s.get (start.rel c.pushDir.opp (i : Int))) = true) :
    ∀ i : Nat, i < bc → start.rel c.pushDir.opp (i : Int) ∉ r.toPush := by
  intro i
  induction i with
  | zero => intro _; simpa [rel_zero] using hs
  | succ i ih =>
    intro hi hm
    rcases hcl _ hm with h1 | h1
    · have : start.rel c.pushDir.opp (i : Int) ∈ r.toPush := by
        have e := rel_opp_step start c.pushDir ((i + 1 : Nat) : Int)
        have e2 : start.rel c.pushDir.opp (((i + 1 : Nat) : Int) - 1) = start.rel c.pushDir.opp (i : Int) := by
          congr 1; omega
        rw [e, e2] at h1; exact h1
      exact ih (by omega) this
    · have e := rel_opp_step start c.pushDir ((i + 1 : Nat) : Int)
      have e2 : start.rel c.pushDir.opp (((i + 1 : Nat) : Int) - 1) = start.rel c.pushDir.opp (i : Int) := by
        congr 1; omega
      rw [e, e2] at h1
      have := hp i (by omega)
      rw [h1] at this; simp [Pushed] at this

theorem added_nodup (start : Pos) (bc : Nat) :
    ((List.range bc).reverse.map (fun (i : Nat) => start.rel c.pushDir.opp (i : Int))).Nodup := by
  have hn : (List.range bc).reverse.Nodup := (List.reverse_perm _).nodup_iff.2 List.nodup_range
  exact List.Pairwise.map _ (fun a b hab hh => by
    by_cases he : a = b
    · exact hab he
    · exact pos_ne_of_ne start _ (a : Int) (b : Int) (by omega) hh) hn


theorem allG (n : Nat) :
    (∀ r start dir r', Gd s c r → Cl s c r → addBlockLine s c n r start dir = some (true, r') →
        Gd s c r' ∧ Cl s c r' ∧ Sub r r' ∧
        (start ∈ r'.toPush ∨ r'.toPush = r.toPush)) ∧
    (∀ r start (ba i : Nat) r', Gd s c r → ba ≤ r.toPush.length →
        (∀ e ∈ r.toPush.drop (r.toPush.length - ba), ∃ k : Int, k < (i : Int) ∧ e = start.rel c.pushDir k) →
        (∀ x ∈ r.toPush, x = start.rel c.pushDir ((i : Int) - 1) ∨ x.rel c.pushDir ∈ r.toPush ∨
          s.get (x.rel c.pushDir) = .air) →
        forward s c n r start ba i = some (true, r') → Gd s c r' ∧ Cl s c r' ∧ Sub r r') ∧
    (∀ r j last r', Gd s c r → Cl s c r → branchLoop s c n r j last = some (true, r') →
        Gd s c r' ∧ Cl s c r' ∧ Sub r r') ∧
    (∀ r fp r', Gd s c r → Cl s c r → addBranching s c n r fp = some (true, r') →
        Gd s c r' ∧ Cl s c r' ∧ Sub r r') ∧
    (∀ r fp fs ds r', Gd s c r → Cl s c r → dirLoop s c n r fp fs ds = some (true, r') →
        Gd s c r' ∧ Cl s c r' ∧ Sub r r') := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r start dir r' _ _ h; simp [addBlockLine] at h
    · intro r start ba i r' _ _ _ _ h; simp [forward] at h
    · intro r j last r' _ _ h; simp [branchLoop] at h
    · intro r fp r' _ _ h; simp [addBranching] at h
    · intro r fp fs ds r' _ _ h; simp [dirLoop] at h
  | succ n ih =>
    obtain ⟨iA, iF, iB, iR, iD⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r start dir r' hg hcl h
      unfold addBlockLine at h
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        rename_i hh
        exact ⟨hg, hcl, Sub.refl _, Or.inr rfl⟩
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        rename_i hh
        exact ⟨hg, hcl, Sub.refl _, Or.inr rfl⟩
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        rename_i hh
        exact ⟨hg, hcl, Sub.refl _, Or.inr rfl⟩
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        rename_i hh
        exact ⟨hg, hcl, Sub.refl _, Or.inl (List.contains_iff_mem.1 hh)⟩
      split at h
      · simp at h
      · rename_i hair hpush hpist hcont hlen
        split at h
        · simp at h
        · simp at h
        · rename_i bc hsc
          obtain ⟨hbc, hch⟩ := stickyChain_ok s c _ _ _ _ _ _ hsc
          have hnair : (s.get start).isAir = false := by simpa using hair
          have hstP : Pushed (s.get start) = true :=
            pushed_of_pushable _ _ _ _ _ _ hnair (by simpa using hpush)
          have hstart : start ∉ r.toPush := fun hm => hcont (List.contains_iff_mem.2 hm)
          have hpi : ∀ i : Nat, i < bc →
              Pushed (s.get (start.rel c.pushDir.opp (i : Int))) = true ∧
              start.rel c.pushDir.opp (i : Int) ≠ c.pistonPos := by
            intro i hi
            by_cases h0 : i = 0
            · subst h0
              have e0 : ((0 : Nat) : Int) = 0 := rfl
              rw [e0, rel_zero]
              exact ⟨hstP, fun hh => hpist (by rw [hh]; exact beq_pos_self _)⟩
            · exact hch i (by omega) hi
          have hnot := added_facts s c r start bc hcl hstart (fun i hi => (hpi i hi).1)
          have hnd := added_nodup c start bc
          have hmem : ∀ e ∈ (List.range bc).reverse.map (fun (i : Nat) => start.rel c.pushDir.opp (i : Int)),
              ∃ i : Nat, i < bc ∧ e = start.rel c.pushDir.opp (i : Int) := by
            intro e he
            simp only [List.mem_map, List.mem_reverse, List.mem_range] at he
            obtain ⟨i, hi, rfl⟩ := he
            exact ⟨i, hi, rfl⟩
          have hmem' : ∀ i : Nat, i < bc → start.rel c.pushDir.opp (i : Int) ∈
              (List.range bc).reverse.map (fun (i : Nat) => start.rel c.pushDir.opp (i : Int)) := by
            intro i hi
            simp only [List.mem_map, List.mem_reverse, List.mem_range]
            exact ⟨i, hi, rfl⟩
          have hlenA : ((List.range bc).reverse.map (fun (i : Nat) => start.rel c.pushDir.opp (i : Int))).length = bc := by simp
          generalize (List.range bc).reverse.map (fun (i : Nat) => start.rel c.pushDir.opp (i : Int)) = added at h hnd hmem hmem' hlenA
          obtain ⟨g1, g2, g3⟩ := hg
          have hg1 : Gd s c { r with toPush := r.toPush ++ added } := by
            refine ⟨g1, ?_, ?_⟩
            · refine List.nodup_append.2 ⟨g2, hnd, ?_⟩
              intro a ha b hb hab
              obtain ⟨i, hi, rfl⟩ := hmem b hb
              exact hnot i hi (hab ▸ ha)
            · intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact g3 q hq
              · obtain ⟨i, hi, rfl⟩ := hmem q hq
                exact hpi i hi
          have hsub : Sub r { r with toPush := r.toPush ++ added } := fun x hx => List.mem_append.2 (Or.inl hx)
          obtain ⟨R1, R2, R3⟩ := iF { r with toPush := r.toPush ++ added } start bc 1 r' hg1
            (by simp [hlenA]) (by
              intro e he
              simp only [List.length_append, hlenA, Nat.add_sub_cancel, List.drop_left'] at he
              obtain ⟨i, hi, rfl⟩ := hmem e he
              exact ⟨-(i : Int), by omega, by rw [rel_opp']⟩) (by
              intro x hx
              rcases List.mem_append.1 hx with hx | hx
              · rcases hcl x hx with h1 | h1
                · exact Or.inr (Or.inl (List.mem_append.2 (Or.inl h1)))
                · exact Or.inr (Or.inr h1)
              · obtain ⟨i, hi, rfl⟩ := hmem x hx
                by_cases h0 : i = 0
                · subst h0; left; simp [rel_zero]
                · right; left
                  refine List.mem_append.2 (Or.inr ?_)
                  have e := rel_opp_step start c.pushDir (i : Int)
                  rw [e]
                  have := hmem' (i - 1) (by omega)
                  have e3 : (((i - 1 : Nat)) : Int) = (i : Int) - 1 := by omega
                  rwa [e3] at this) h
          exact ⟨R1, R2, hsub.trans R3, Or.inl (R3 _ (List.mem_append.2 (Or.inr (by
            have := hmem' 0 (by omega)
            have e0 : ((0 : Nat) : Int) = 0 := rfl
            rwa [e0, rel_zero] at this))))⟩
    · intro r start ba i r' hg hba hinv hfi h
      unfold forward at h
      dsimp only at h
      have hposlast : ∀ x, x = start.rel c.pushDir ((i : Int) - 1) →
          x.rel c.pushDir = start.rel c.pushDir (i : Int) := by
        intro x hx; subst hx; rw [rel_step]; congr 1; omega
      split at h
      · rename_i cp hcp
        obtain ⟨hc, he⟩ := idxOf_some _ _ _ hcp
        have hlt : cp < r.toPush.length - ba := by
          refine Nat.lt_of_not_le fun hn => ?_
          have hm : r.toPush[cp] ∈ r.toPush.drop (r.toPush.length - ba) := by
            rw [List.mem_iff_getElem]
            exact ⟨cp - (r.toPush.length - ba), by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩
          obtain ⟨k, hk, hek⟩ := hinv _ hm
          rw [he] at hek
          exact rel_ne _ _ _ _ hk hek.symm
        have hperm := reorder_perm r.toPush ba cp (by omega)
        have hposin : start.rel c.pushDir (i : Int) ∈ r.toPush := by rw [← he]; exact List.getElem_mem hc
        obtain ⟨g1, g2, g3⟩ := hg
        have hg1 : Gd s c { r with toPush := reorder r.toPush ba cp } :=
          ⟨g1, hperm.nodup_iff.2 g2, fun q hq => g3 q (hperm.mem_iff.1 hq)⟩
        have hcl1 : Cl s c { r with toPush := reorder r.toPush ba cp } := by
          intro x hx
          have hx' := hperm.mem_iff.1 hx
          rcases hfi x hx' with h1 | h1 | h1
          · left; exact hperm.mem_iff.2 (by rw [hposlast x h1]; exact hposin)
          · left; exact hperm.mem_iff.2 h1
          · right; exact h1
        obtain ⟨R1, R2, R3⟩ := iB _ _ _ _ hg1 hcl1 h
        exact ⟨R1, R2, fun x hx => R3 x (hperm.mem_iff.2 hx)⟩
      · rename_i hnone
        have hnin : start.rel c.pushDir (i : Int) ∉ r.toPush := by
          intro hm
          have := List.findIdx?_eq_none_iff.1 hnone _ hm
          simp at this
        obtain ⟨g1, g2, g3⟩ := hg
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          rename_i hair
          refine ⟨⟨g1, g2, g3⟩, ?_, Sub.refl _⟩
          intro x hx
          rcases hfi x hx with h1 | h1 | h1
          · right; rw [hposlast x h1]; exact isAir_eq _ (by simpa using hair)
          · left; exact h1
          · right; exact h1
        split at h
        · simp at h
        split at h
        · exfalso; rename_i hp; rw [pr_ne_popped] at hp; simp at hp
        split at h
        · simp at h
        · rename_i hair hpp hpop hge
          simp only [Bool.or_eq_true, not_or] at hpp
          have hpush : Pushed (s.get (start.rel c.pushDir (i : Int))) = true := by
            refine pushed_of_pushable s _ (start.rel c.pushDir (i : Int)) c.pushDir true c.pushDir
              (by simpa using hair) ?_
            simpa using hpp.1
          have hne : start.rel c.pushDir (i : Int) ≠ c.pistonPos := fun hh =>
            hpp.2 (by rw [hh]; exact beq_pos_self _)
          have hg2 : Gd s c { r with toPush := r.toPush ++ [start.rel c.pushDir (i : Int)] } := by
            refine ⟨g1, ?_, ?_⟩
            · exact List.nodup_append.2 ⟨g2, by simp, by
                intro a ha b hb hab; simp at hb; subst hb; exact hnin (hab ▸ ha)⟩
            · intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact g3 q hq
              · simp at hq; subst hq; exact ⟨hpush, hne⟩
          obtain ⟨R1, R2, R3⟩ := iF _ start (ba + 1) (i + 1) r' hg2 (by simp; omega) (by
              intro e he
              rw [show (r.toPush ++ [start.rel c.pushDir (i : Int)]).length - (ba + 1) = r.toPush.length - ba by simp,
                List.drop_append_of_le_length (by omega)] at he
              rcases List.mem_append.1 he with h1 | h1
              · obtain ⟨k, hk, hek⟩ := hinv _ h1
                exact ⟨k, by push_cast; omega, hek⟩
              · simp at h1; exact ⟨i, by push_cast; omega, h1⟩) (by
              intro x hx
              rcases List.mem_append.1 hx with hx | hx
              · rcases hfi x hx with h1 | h1 | h1
                · right; left; rw [hposlast x h1]; exact List.mem_append.2 (Or.inr (by simp))
                · right; left; exact List.mem_append.2 (Or.inl h1)
                · right; right; exact h1
              · simp at hx; left; subst hx; congr 1; push_cast; omega) h
          exact ⟨R1, R2, fun x hx => R3 x (List.mem_append.2 (Or.inl hx))⟩
    · intro r j last r' hg hcl h
      unfold branchLoop at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨hg, hcl, Sub.refl _⟩
      split at h
      · simp at h
      split at h
      · split at h
        · simp at h
        · simp at h
        · rename_i hh
          obtain ⟨R1, R2, R3⟩ := iR _ _ _ hg hcl hh
          obtain ⟨S1, S2, S3⟩ := iB _ _ _ _ R1 R2 h
          exact ⟨S1, S2, R3.trans S3⟩
      · exact iB _ _ _ _ hg hcl h
    · intro r fp r' hg hcl h
      unfold addBranching at h
      exact iD _ _ _ _ _ hg hcl h
    · intro r fp fs ds r' hg hcl h
      unfold dirLoop at h
      dsimp only at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨hg, hcl, Sub.refl _⟩
      · rename_i m d ds hm
        obtain rfl : n = m := by omega
        split at h
        · split at h
          · split at h
            · simp at h
            · simp at h
            · rename_i hh
              obtain ⟨R1, R2, R3, -⟩ := (iA _ _ _ _ hg hcl hh)
              obtain ⟨S1, S2, S3⟩ := iD _ _ _ _ _ R1 R2 h
              exact ⟨S1, S2, R3.trans S3⟩
          · exact iD _ _ _ _ _ hg hcl h
        · exact iD _ _ _ _ _ hg hcl h

theorem resolveLoop_ok (k : Nat) :
    ∀ (r : RSt) (i : Nat) (r' : RSt), Gd s c r → Cl s c r → resolveLoop s c k r i = some (true, r') →
      Gd s c r' ∧ Cl s c r' ∧ Sub r r' := by
  induction k with
  | zero => intro r i r' _ _ h; simp [resolveLoop] at h
  | succ k ih =>
    intro r i r' hg hcl h
    unfold resolveLoop at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact ⟨hg, hcl, Sub.refl _⟩
    · split at h
      · split at h
        · simp at h
        · simp at h
        · rename_i hh
          obtain ⟨R1, R2, R3⟩ := (allG s c resolverFuel).2.2.2.1 _ _ _ hg hcl hh
          obtain ⟨S1, S2, S3⟩ := ih _ _ _ R1 R2 h
          exact ⟨S1, S2, R3.trans S3⟩
      · exact ih _ _ _ hg hcl h

theorem rel_ne_self (p : Pos) (d : Dir) (k : Int) (hk : k ≠ 0) : p.rel d k ≠ p := by
  intro h
  have := rel_zero p d
  exact pos_ne_of_ne p d k 0 hk (h.trans this.symm)

end

/-- All facts about a successful resolve. -/
theorem resolve_facts (s : St) (p : Pos) (d : Dir) (e : Bool) (r : RSt)
    (h : resolve s p d e = some (true, r)) :
    r.toDestroy = [] ∧ r.toPush.Nodup ∧ r.toPush.length ≤ 12 ∧
    (∀ q ∈ r.toPush, Pushed (s.get q) = true ∧ q ≠ p) ∧
    (r.toPush ≠ [] → (if e then p.rel d else p.rel d 2) ∈ r.toPush) ∧
    (∀ x ∈ r.toPush, x.rel (if e then d else d.opp) ∈ r.toPush ∨ s.get (x.rel (if e then d else d.opp)) = .air) := by
  have hlen := resolve_le12 s p d e r h
  unfold resolve at h
  dsimp only at h
  generalize (if e = true then p.rel d else p.rel d 2) = start at h ⊢
  split at h
  · split at h
    · exfalso
      rename_i h2
      simp only [Bool.and_eq_true] at h2
      rw [pr_ne_popped] at h2; simp at h2
    · simp at h
  · split at h
    · simp at h
    · simp at h
    · rename_i r0 hA
      have g0 : Gd s (RCtx.mk' p d e) {} :=
        ⟨rfl, by simp, by intro q hq; simp at hq⟩
      have c0 : Cl s (RCtx.mk' p d e) {} := by intro x hx; simp at hx
      obtain ⟨G1, C1, S1, hst⟩ := (allG s (RCtx.mk' p d e) resolverFuel).1 _ _ _ _ g0 c0 hA
      obtain ⟨G2, C2, S2⟩ := resolveLoop_ok s _ _ _ _ _ G1 C1 h
      obtain ⟨a1, a2, a3⟩ := G2
      refine ⟨a1, a2, hlen, fun q hq => ⟨(a3 q hq).1, ?_⟩, ?_, C2⟩
      · have := (a3 q hq).2; simpa [RCtx.mk'] using this
      · intro hne
        rcases hst with hs | hs
        · exact S2 _ hs
        · exfalso; apply hne
          have h0 : r0.toPush = [] := hs
          unfold resolveLoop at h
          simp [h0] at h
          subst h
          exact h0
end UM.Speed
