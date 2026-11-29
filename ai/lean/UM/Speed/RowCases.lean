/-
  UM.Speed.RowCases : what the FRONTMOST piston of a row can do (slime-free, travel direction d), and the precise
  statement still needed for the "cargo" case.

  Frontmost piston p of its row: no piston at p + j·d, j > 0. A successful non-empty move by p is one of
    (F1) facing d, extending   : pushes the ray ahead of p; every moved block is a NON-PISTON of p's row;
    (F2) facing d, retracting  : pulls exactly one block, p + 2d, a NON-PISTON of p's row (it moves backward, −d);
    (B1) facing −d, extending  : pushes the ray behind p backward (every moved block moves −d);
    (B2) facing −d, retracting : pulls exactly one block, p − 2d, forward (a single-block move, wastes 11 of 12);
    (S)  facing sideways       : every moved block moves perpendicular to d (impossible in an axis machine).
  (N) cargo: p never makes a non-empty move. Then the bound would improve by swapping p for glass, IF the swapped
  world is again a valid machine with the same period and displacement: `CargoSwap` below is exactly that
  requirement, and `cargo_gain` proves the gain from it.
-/
import UM.Speed.SlimeFreeDens

namespace UM.Speed
open UM

/-- p is the frontmost piston of its row (along d): no piston ahead of it. -/
def FrontPiston (s : St) (d : Dir) (p : Pos) : Prop :=
  pistonT (s.get p).btype = true ∧ ∀ j : Int, 0 < j → pistonT (s.get (p.rel d j)).btype = false

theorem dir_cases (f d : Dir) : f = d ∨ f = d.opp ∨ (f ≠ d ∧ f ≠ d.opp) := by
  by_cases h1 : f = d
  · exact Or.inl h1
  · by_cases h2 : f = d.opp
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- THE CASE SPLIT for one successful non-empty move (resolve) of the frontmost piston p of its row, facing f,
    extending or retracting (`e`), in a slime-free state. For a retraction the arm cell is air (moveBlocks clears
    the head before resolving). -/
theorem front_cases (s : St) (d f : Dir) (p : Pos) (e : Bool) (r : RSt) (hsf : SlimeFree s)
    (hfr : FrontPiston s d p) (h : resolve s p f e = some (true, r)) (hne : r.toPush ≠ [])
    (harm : e = false → (s.world (p.rel f)).isAir = true) :
    -- F1
    (f = d ∧ e = true ∧ ∀ q ∈ r.toPush, pistonT (s.get q).btype = false ∧ ∃ j : Int, 0 < j ∧ q = p.rel d j) ∨
    -- F2
    (f = d ∧ e = false ∧ r.toPush = [p.rel d 2] ∧ pistonT (s.get (p.rel d 2)).btype = false) ∨
    -- B1
    (f = d.opp ∧ e = true ∧ ∃ k : Nat, 0 < k ∧ k ≤ 12 ∧ r.toPush = rayP p d.opp k) ∨
    -- B2
    (f = d.opp ∧ e = false ∧ r.toPush = [p.rel d.opp 2]) ∨
    -- S
    (f ≠ d ∧ f ≠ d.opp) := by
  rcases dir_cases f d with rfl | rfl | hs
  · cases e
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_, hfr.2 2 (by omega)⟩)
      rcases pullOne s p f r hsf (harm rfl) h with h0 | h1
      · exact absurd h0 hne
      · exact h1
    · exact Or.inl ⟨rfl, rfl, fun q hq => by
        obtain ⟨-, hp, hj⟩ := front_push_nonpiston s p f r hsf h hfr.2 q hq
        exact ⟨hp, hj⟩⟩
  · cases e
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)))
      rcases pullOne s p d.opp r hsf (harm rfl) h with h0 | h1
      · exact absurd h0 hne
      · exact h1
    · obtain ⟨k, hk, hr⟩ := pushRayP s p d.opp r hsf h
      refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, k, ?_, hk, hr⟩))
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; exact absurd (by rw [hr]; rfl) hne
      · exact h0
  · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))

/-! ## The cargo case: what has to be proved -/

/-- the world with the cell p replaced by glass. -/
def swapGlass (s : St) (p : Pos) : St := { s with world := updFun s.world p .glass }

/-- [REQUIREMENT for the cargo case] for a given notion `cargo s T p` ("the retracted piston at p never makes a
    non-empty move and never acts during the period"), swapping it for glass leaves a valid machine with the same
    period T and displacement v. Intended `cargo`: the piston never extends, never retracts and receives no event
    that changes anything; known obstacles to proving the swap: it is a statement about TWO runs in lockstep (the
    engine inductions so far follow one run), and glass differs from a piston for note-block instruments above it
    and for power (a powered piston queues extension events). -/
def CargoSwap (cargo : St → Nat → Pos → Prop) : Prop :=
  ∀ s T v p, ValidFMI Inv3' s T v → cargo s T p → (∃ sk f, s.world p = .piston sk f false) →
    ValidFMI Inv3' (swapGlass s p) T v

theorem swap_view (s : St) (p : Pos) : (swapGlass s p).view = ⟨updFun s.world p .glass, s.view.be⟩ := rfl

theorem swap_view_real (s : St) (p q : Pos) (sk : Bool) (f : Dir) (hp : s.world p = .piston sk f false) :
    (swapGlass s p).view.real q = s.view.real q := by
  by_cases h : q = p
  · subst h; simp [St.view, View.real, swapGlass, updFun, hp, realBS]
  · rw [swap_view]; simp only [View.real, updFun, h, ite_false]; rfl

theorem swap_view_pist (s : St) (p q : Pos) (sk : Bool) (f : Dir) (hp : s.world p = .piston sk f false) :
    (swapGlass s p).view.realK pistonT q = (s.view.realK pistonT q && decide (q ≠ p)) := by
  by_cases h : q = p
  · subst h; simp [View.realK, View.blk, St.view, View.real, swapGlass, updFun, hp, realBS, pistonT, BS.btype]
  · rw [swap_view]; simp only [View.realK, View.blk, View.real, updFun, h, ite_false]
    simp [h]; rfl

theorem cnt_filter_split {α} [DecidableEq α] (L : List α) (P : α → Bool) (p : α) (hL : L.Nodup) (hp : p ∈ L)
    (hPp : P p = true) : (L.filter P).length = (L.filter (fun q => P q && decide (q ≠ p))).length + 1 := by
  induction L with
  | nil => cases hp
  | cons a t ih =>
    have hnd := List.nodup_cons.1 hL
    rcases List.mem_cons.1 hp with rfl | hpt
    · have e1 : (t.filter (fun q => P q && decide (q ≠ p))) = t.filter P := by
        apply List.filter_congr; intro x hx
        have : x ≠ p := fun e => hnd.1 (e ▸ hx)
        simp [this]
      rw [List.filter_cons_of_pos hPp, List.filter_cons_of_neg (by simp), e1]; rfl
    · have hap : a ≠ p := fun e => hnd.1 (e ▸ hpt)
      have := ih hnd.2 hpt
      by_cases ha : P a = true
      · simp [List.filter_cons, ha, hap]; omega
      · simp [List.filter_cons, ha]; exact this

/-- CARGO GAIN: if the cargo swap is valid, a machine with m non-pistons and a cargo piston satisfies the bound
    with m + 1 non-pistons: |v|₁ (13 C − 12 (m + 1)) ≤ 4 (C − m − 1) T. -/
theorem cargo_gain (cargo : St → Nat → Pos → Prop) (hS : CargoSwap cargo) (s : St) (T : Nat) (v : Vec)
    (hv : ValidFMI Inv3' s T v) (L : List Pos) (hL : L.Nodup) (hc : ∀ q, s.world q ≠ .air → q ∈ L)
    (p : Pos) (sk : Bool) (f : Dir) (hp : s.world p = .piston sk f false) (hcg : cargo s T p) (m : Nat)
    (hm : cntK pistonT L s.view + m ≤ cntK allT L s.view) :
    v.norm1 * (13 * cntK allT L s.view - 12 * (m + 1)) ≤ 4 * (cntK allT L s.view - (m + 1)) * T := by
  have hv' := hS s T v p hv hcg ⟨sk, f, hp⟩
  have hpL : p ∈ L := hc p (by rw [hp]; simp)
  have hc' : ∀ q, (swapGlass s p).world q ≠ .air → q ∈ L := by
    intro q hq
    by_cases h : q = p
    · exact h ▸ hpL
    · exact hc q (by simpa [swapGlass, updFun, h] using hq)
  have eC : cntK allT L (swapGlass s p).view = cntK allT L s.view := by
    unfold cntK; congr 1; apply List.filter_congr; intro q _
    simp [View.realK, allT, swap_view_real s p q sk f hp]
  have eN : cntK pistonT L (swapGlass s p).view + 1 = cntK pistonT L s.view := by
    unfold cntK
    rw [cnt_filter_split L (s.view.realK pistonT) p hL hpL
      (by simp [View.realK, View.blk, St.view, View.real, hp, realBS, pistonT]; cases sk <;> simp [BS.btype])]
    congr 2; apply List.filter_congr; intro q _
    exact swap_view_pist s p q sk f hp
  have := densityBound_m (swapGlass s p) T v hv' L hL hc' (m + 1) (by omega)
  rwa [eC] at this

end UM.Speed
#print axioms UM.Speed.front_cases
#print axioms UM.Speed.cargo_gain
