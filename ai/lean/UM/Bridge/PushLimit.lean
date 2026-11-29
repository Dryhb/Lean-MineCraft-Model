import UM.Resolver

namespace UM

theorem rel_opp' (p : Pos) (d : Dir) (m : Int) : p.rel d.opp m = p.rel d (-m) := by
  cases d <;> simp [Pos.rel, Dir.opp, Dir.step] <;> omega

theorem rel_ne (p : Pos) (d : Dir) (k i : Int) (h : k < i) : p.rel d k ≠ p.rel d i := by
  intro he
  cases d <;> simp [Pos.rel, Dir.step] at he <;> omega

theorem stickyChain_le (s : St) (c : RCtx) (size : Nat) (start : Pos) :
    ∀ (k : Nat) (ns : BS) (bc b : Nat), bc + size ≤ 12 →
      stickyChain s c size start k ns bc = some (some b) → b + size ≤ 12 := by
  intro k
  induction k with
  | zero => intro ns bc b _ h; simp [stickyChain] at h
  | succ k ih =>
    intro ns bc b hb h
    unfold stickyChain at h
    dsimp only at h
    split at h
    · simp at h; omega
    · split at h
      · simp at h; omega
      · split at h
        · simp at h
        · exact ih _ _ _ (by omega) h

theorem reorder_len (l : List Pos) (a c : Nat) (h : a + c ≤ l.length) :
    (reorder l a c).length = l.length := by
  simp [reorder]; omega

theorem posbeq (a b : Pos) (h : (a == b) = true) : a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqPos.beq] at h
  simp at h
  simp [h]

theorem idxOf_some (l : List Pos) (p : Pos) (cp : Nat) (h : idxOf l p = some cp) :
    ∃ hc : cp < l.length, l[cp] = p := by
  unfold idxOf at h
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hc, hp, _⟩ := h
  exact ⟨hc, posbeq _ _ hp⟩

theorem allP (s : St) (c : RCtx) (n : Nat) :
    (∀ r start dir b r', r.toPush.length ≤ 12 → addBlockLine s c n r start dir = some (b, r') →
        r'.toPush.length ≤ 12) ∧
    (∀ r start (ba i : Nat) b r', ba ≤ r.toPush.length → r.toPush.length ≤ 12 →
        (∀ e ∈ r.toPush.drop (r.toPush.length - ba), ∃ k : Int, k < (i : Int) ∧ e = start.rel c.pushDir k) →
        forward s c n r start ba i = some (b, r') → r'.toPush.length ≤ 12) ∧
    (∀ r j last b r', r.toPush.length ≤ 12 → branchLoop s c n r j last = some (b, r') →
        r'.toPush.length ≤ 12) ∧
    (∀ r fp b r', r.toPush.length ≤ 12 → addBranching s c n r fp = some (b, r') →
        r'.toPush.length ≤ 12) ∧
    (∀ r fp fs ds b r', r.toPush.length ≤ 12 → dirLoop s c n r fp fs ds = some (b, r') →
        r'.toPush.length ≤ 12) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r start dir b r' _ h; simp [addBlockLine] at h
    · intro r start ba i b r' _ _ _ h; simp [forward] at h
    · intro r j last b r' _ h; simp [branchLoop] at h
    · intro r fp b r' _ h; simp [addBranching] at h
    · intro r fp fs ds b r' _ h; simp [dirLoop] at h
  | succ n ih =>
    obtain ⟨iA, iF, iB, iR, iD⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r start dir b r' hr h
      unfold addBlockLine at h
      dsimp only at h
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
      · rename_i hlt
        split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
        · rename_i bc hsc
          have hb := stickyChain_le s c r.toPush.length start 16 (s.get start) 1 bc (by omega) hsc
          refine iF _ start bc 1 b r' (by simp) (by simp; omega) ?_ h
          intro e he
          dsimp only at he
          simp only [List.length_append, List.length_map, List.length_reverse, List.length_range,
            Nat.add_sub_cancel, List.drop_left'] at he
          simp only [List.mem_map, List.mem_reverse, List.mem_range] at he
          obtain ⟨m, hm, rfl⟩ := he
          exact ⟨-(m : Int), by omega, by rw [rel_opp']⟩
    · intro r start ba i b r' hba hr hinv h
      unfold forward at h
      dsimp only at h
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
        refine iB _ _ _ _ _ ?_ h
        show (reorder r.toPush ba cp).length ≤ 12
        rw [reorder_len _ _ _ (by omega)]; exact hr
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
        · rename_i hge
          refine iF _ start (ba + 1) (i + 1) b r' (by simp; omega) (by simp; omega) ?_ h
          intro e he
          dsimp only at he
          rw [show (r.toPush ++ [start.rel c.pushDir ↑i]).length - (ba + 1) = r.toPush.length - ba by simp,
            List.drop_append_of_le_length (by omega)] at he
          rcases List.mem_append.mp he with h1 | h1
          · obtain ⟨k, hk, hek⟩ := hinv _ h1
            exact ⟨k, by push_cast; omega, hek⟩
          · simp at h1; exact ⟨i, by push_cast; omega, h1⟩
    · intro r j last b r' hr h
      unfold branchLoop at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      split at h
      · simp at h
      split at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          rename_i hh
          exact iR _ _ _ _ hr hh
        · rename_i hh
          exact iB _ _ _ _ _ (iR _ _ _ _ hr hh) h
      · exact iB _ _ _ _ _ hr h
    · intro r fp b r' hr h
      unfold addBranching at h
      exact iD _ _ _ _ _ _ hr h
    · intro r fp fs ds b r' hr h
      unfold dirLoop at h
      dsimp only at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
      · rename_i m d ds hm
        obtain rfl : n = m := by omega
        split at h
        · split at h
          · split at h
            · simp at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
              rename_i hh
              exact iA _ _ _ _ _ hr hh
            · rename_i hh
              exact iD _ _ _ _ _ _ (iA _ _ _ _ _ hr hh) h
          · exact iD _ _ _ _ _ _ hr h
        · exact iD _ _ _ _ _ _ hr h

theorem resolveLoop_le (s : St) (c : RCtx) :
    ∀ (k : Nat) (r : RSt) (i : Nat) (b : Bool) (r' : RSt), r.toPush.length ≤ 12 →
      resolveLoop s c k r i = some (b, r') → r'.toPush.length ≤ 12 := by
  intro k
  induction k with
  | zero => intro r i b r' _ h; simp [resolveLoop] at h
  | succ k ih =>
    intro r i b r' hr h
    unfold resolveLoop at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hr
    · split at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          rename_i hh
          exact (allP s c resolverFuel).2.2.2.1 _ _ _ _ hr hh
        · rename_i hh
          exact ih _ _ _ _ ((allP s c resolverFuel).2.2.2.1 _ _ _ _ hr hh) h
      · exact ih _ _ _ _ hr h

theorem resolve_le12 (s : St) (p : Pos) (d : Dir) (e : Bool) (r : RSt) :
    resolve s p d e = some (true, r) → r.toPush.length ≤ 12 := by
  intro h
  unfold resolve at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (exfalso; simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp; done)
    | exact resolveLoop_le s _ _ _ _ _ _ ((allP s _ resolverFuel).1 {} _ _ _ _ (show 0 ≤ 12 by decide) ‹addBlockLine _ _ _ _ _ _ = _›) h

end UM
