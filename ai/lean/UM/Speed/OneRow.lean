/-
  UM.Speed.OneRow : a horizontal ONE-ROW machine cannot move (slime allowed).

  Ranks = the real blocks in order along the row, rear (0) to front (C - 1).
  CORE [P] (`oneRow_core`, pure combinatorics):
    (1) no forward push ever happens: take the rearmost pushing piston i; it needs power, so a block sits directly
        behind it (rank i - 1, power lemma below). That block must advance: a push needs a pusher of rank < i - 1
        (none: i is the rearmost pusher); a pull needs a backward sticky puller j > i - 1 with every block strictly
        between them sticky (slime/honey) – but if j > i the pusher i (a piston) would be sticky, and j = i is
        impossible (i faces forward). Contradiction.
    (2) the frontmost block can only advance by a push (no puller ahead of it): impossible by (1).
  POWER LEMMA [P] (`oneRow_power`): if every cell off the row emits nothing and conducts nothing (air, heads,
    moving cells), a powered piston on the row facing along it has a non-air cell directly behind it.
  BRIDGE [H] (`OneRowBridge`, tracked hypothesis): from an engine run of a one-row machine with v ≠ 0 we get the
    rank data of the core: order of blocks fixed over the period and every block advances; every forward move of a
    block is a push by a lower-rank forward piston that extends then, or a pull by a higher-rank backward sticky
    piston extending during the period with only sticky blocks in between (slime-free case: pushRayP, pullOne [P']);
    each push happens in a state where off-row cells are signal-free; the block behind a pusher has rank i - 1.
-/
import UM.Speed.NonPiston
import UM.ModelFacts3

namespace UM.Speed
open UM

/-! ## Power lemma (engine) -/

def SigFree (b : BS) : Prop := (∀ e, b.signal e = 0) ∧ b.conductor = false

/-- off-row cells (not of the form p + k·d) emit and conduct nothing. -/
def OffRowFree (s : St) (p : Pos) (d : Dir) : Prop := ∀ q, (∀ k : Int, q ≠ p.rel d k) → SigFree (s.get q)

theorem sigFree_no_signal {s : St} {q : Pos} (h : SigFree (s.get q)) (e : Dir) : s.hasSignal q e = false := by
  simp [St.hasSignal, St.signalAt, h.2, h.1 e]

def Horiz (d : Dir) : Prop := d = .north ∨ d = .south ∨ d = .east ∨ d = .west

theorem off_side (p : Pos) (d d' : Dir) (hd : Horiz d) (h1 : d' ≠ d) (h2 : d' ≠ d.opp) :
    ∀ k : Int, p.rel d' ≠ p.rel d k := by
  intro k hk
  rcases hd with rfl | rfl | rfl | rfl <;> cases d' <;>
    simp_all [Pos.rel, Dir.step, Dir.opp, Pos.mk.injEq] <;> omega

theorem off_up (p : Pos) (d d' : Dir) (hd : Horiz d) (h1 : d' ≠ .down) :
    ∀ k : Int, (p.up).rel d' ≠ p.rel d k := by
  intro k hk
  rcases hd with rfl | rfl | rfl | rfl <;> cases d' <;>
    simp_all [Pos.rel, Pos.up, Dir.step, Pos.mk.injEq] <;> omega

/-- POWER LEMMA [P]: a powered retracted piston at p facing d (horizontal) in a world whose off-row cells are
    signal-free has a non-air cell directly behind it (p − d). -/
theorem oneRow_power (s : St) (p : Pos) (d : Dir) (hd : Horiz d) (sk : Bool) (e : Bool)
    (hp : s.get p = .piston sk d e) (hoff : OffRowFree s p d) (hsig : s.pistonSignal p d = true) :
    s.get (p.rel d.opp) ≠ .air := by
  intro hair
  simp only [St.pistonSignal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hsig
  rcases hsig with (⟨d', -, hne, hd'⟩ | hd') | ⟨d', -, hdn, hd'⟩
  · by_cases h2 : d' = d.opp
    · subst h2; simp [St.hasSignal, St.signalAt, hair, BS.conductor, BS.signal] at hd'
    · have hne' : d' ≠ d := by intro e; subst e; exact absurd hne (by cases d' <;> decide)
      rw [sigFree_no_signal (hoff _ (off_side p d d' hd hne' h2))] at hd'; cases hd'
  · simp [St.hasSignal, St.signalAt, hp, BS.conductor, BS.signal] at hd'
  · have hdn' : d' ≠ .down := by intro e; subst e; exact absurd hdn (by decide)
    rw [sigFree_no_signal (hoff _ (off_up p d d' hd hdn'))] at hd'; cases hd'

/-! ## Combinatorial core -/

/-- Rank data of a one-row machine over one period. -/
structure Trace1D where
  C : Nat
  fwd : Nat → Prop        -- rank i is a piston facing the travel direction
  bwd : Nat → Prop        -- rank i is a piston facing backward
  sticky : Nat → Prop     -- rank i is slime / honey
  pushers : Nat → Prop    -- forward pistons that extend during the period
  pullers : Nat → Prop    -- backward sticky pistons that extend during the period

/-- the hypotheses the core needs (all but power, which `oneRow_power` supplies). -/
structure Trace1D.OK (t : Trace1D) : Prop where
  pos : 0 < t.C
  disj : ∀ i, t.fwd i → ¬ t.bwd i
  pist : ∀ i, (t.fwd i ∨ t.bwd i) → ¬ t.sticky i
  push : ∀ i, t.pushers i → t.fwd i ∧ i < t.C
  pull : ∀ j, t.pullers j → t.bwd j
  move : ∀ r, r < t.C → (∃ i, t.pushers i ∧ i < r) ∨
    (∃ j, t.pullers j ∧ r < j ∧ j < t.C ∧ ∀ x, r < x → x < j → t.sticky x)

/-- CORE [P]: with power (a pusher has a block behind it: rank > 0), the trace is impossible. -/
theorem oneRow_core (t : Trace1D) (h : t.OK) (hpow : ∀ i, t.pushers i → 0 < i) : False := by
  -- (1) no pusher, by strong induction on the rank (the rearmost pusher argument)
  have hnone : ∀ n, ∀ i, i < n → ¬ t.pushers i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi hpi
      have hpos := hpow i hpi
      have ⟨hf, hlt⟩ := h.push i hpi
      rcases h.move (i - 1) (by omega) with ⟨i', hi', hilt⟩ | ⟨j, hj, hrj, _, hst⟩
      · exact ih i' (by omega) hi'
      · by_cases hjj : j = i
        · subst hjj; exact h.disj _ hf (h.pull _ hj)
        · exact h.pist i (Or.inl hf) (hst i (by omega) (by omega))
  -- (2) the frontmost block can only be pushed
  rcases h.move (t.C - 1) (by have := h.pos; omega) with ⟨i, hi, _⟩ | ⟨j, _, hrj, hjc, _⟩
  · exact hnone (i + 1) i (by omega) hi
  · omega

/-! ## The engine statement -/

/-- a horizontal one-row machine: valid start, all real blocks on the line p0 + k·d, axis-only moves, no 0-tick,
    end state = start shifted by v (slime allowed). -/
def OneRowMachine (s : St) (T : Nat) (v : Vec) (d : Dir) (p0 : Pos) : Prop :=
  WFI Inv3' s ∧ 0 < T ∧ Horiz d ∧ (∀ q, s.view.real q = true → ∃ k : Int, q = p0.rel d k) ∧
  ∃ s', UM.Facts3.ReachAx' d.axis T s s' ∧ Obs.Eq s'.obs (s.obs.shift v)

/-- [TRACKED HYPOTHESIS, see the header] the engine run of a moving one-row machine yields the rank data, and each
    push happens in a state where the pusher (retracted, facing d) is powered, off-row cells are signal-free, and a
    non-air cell behind it is the block of rank i - 1. -/
def OneRowBridge : Prop :=
  ∀ s T v d p0, OneRowMachine s T v d p0 → v.norm1 ≠ 0 →
    ∃ d', (d' = d ∨ d' = d.opp) ∧    -- the travel direction along the row
    ∃ t : Trace1D, t.OK ∧ ∀ i, t.pushers i → ∃ (u : St) (p : Pos) (sk : Bool),
      u.get p = .piston sk d' false ∧ OffRowFree u p d' ∧ u.pistonSignal p d' = true ∧
      (u.get (p.rel d'.opp) ≠ .air → 0 < i)

theorem horiz_opp {d : Dir} (h : Horiz d) : Horiz d.opp := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Horiz, Dir.opp]

/-- ONE-ROW THEOREM [P from the tracked bridge]: a horizontal one-row machine does not move. -/
theorem oneRow_static (hB : OneRowBridge) (s : St) (T : Nat) (v : Vec) (d : Dir) (p0 : Pos)
    (hm : OneRowMachine s T v d p0) : v.norm1 = 0 := by
  apply Classical.byContradiction; intro hv
  obtain ⟨d', hd', t, hok, hpw⟩ := hB s T v d p0 hm hv
  have hh : Horiz d' := by
    rcases hd' with rfl | rfl
    · exact hm.2.2.1
    · exact horiz_opp hm.2.2.1
  refine oneRow_core t hok (fun i hi => ?_)
  obtain ⟨u, p, sk, hp, hoff, hsig, hbeh⟩ := hpw i hi
  exact hbeh (oneRow_power u p d' hh sk false hp hoff hsig)

end UM.Speed
#print axioms UM.Speed.oneRow_power
#print axioms UM.Speed.oneRow_core
#print axioms UM.Speed.oneRow_static
