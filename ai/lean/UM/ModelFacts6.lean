/-
  UM.ModelFacts6 : ten facts chosen for later speed-bound proofs (see MODEL_FACTS3.md, "best 10").
  B1 weight bound, B2 transient speed bound, B3/B4 event-time power, B5/B6 power cones and counting,
  B7-B9 phase discipline, B10 no new emitter in the event phase (ModelFacts7).
-/
import UM.ModelFacts5
import UM.ModelFacts3
import UM.Speed.InvEmit

namespace UM.Facts6
open UM UM.Speed UM.Speed.X UM.Facts UM.Facts2 UM.Facts3

/-! ## B1. Every real cell carries a weight ≤ 3 -/

theorem w_le3 (V : View) (p : Pos) : V.w p ≤ 3 := by
  unfold View.w rem
  split
  · split <;> omega
  · split
    · split <;> omega
    · omega
  · omega

theorem sum_le3 (l : List Pos) (V : View) : (l.map V.w).sum ≤ 3 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := w_le3 V x; omega

/-- B1 (G). The potential is at most 3 per real block: pot ≤ 3·C. -/
theorem b1_pot_le (L : List Pos) (V : View) : pot L V ≤ 3 * cnt L V := sum_le3 _ V

/-! ## B2. Transient speed bound -/

/-- B2 (G). Transient speed bound (no periodicity): over any no-0-tick run of T ticks from a valid state that
    loses no real block, the real blocks' total displacement along any unit direction u satisfies
    13·Δφ ≤ 4·(T+3)·C. So every machine, periodic or not, averages at most 4/13 blocks per tick per block
    in the long run (the +3 is the start-up slack of the weights). -/
theorem b2_transient (T : Nat) {s s' : St} (hw : WFI Inv'' s) (hr : ReachNZT T s s') (L : List Pos)
    (hc : Cov L s s') (hcnt : cnt L s'.view = cnt L s.view) (u : Vec) (hu : u.unit) :
    13 * (phi L u s'.view - phi L u s.view) ≤ 4 * ((T + 3) * cnt L s.view : Nat) := by
  obtain ⟨S, P, hSP, A, -⟩ := UM.Facts4.chainI'' T hw hr
  obtain ⟨q1, q2⟩ := (A u L hu hc).2 hcnt
  have hp := b1_pot_le L s'.view
  rw [hcnt] at hp
  have h3 : 13 * S ≤ 4 * ((T + 3) * cnt L s.view) := by
    have : T * cnt L s.view + 3 * cnt L s.view = (T + 3) * cnt L s.view := by rw [Nat.add_mul]
    generalize T * cnt L s.view = X at q2 this
    omega
  have : (13 * S : Int) ≤ 4 * ((T + 3) * cnt L s.view : Nat) := by exact_mod_cast h3
  omega

/-! ## B3 / B4. Event-time power check -/

/-- B3 (G). A piston extension event (b0 = 0) succeeds only if the piston is powered when the event runs. -/
theorem b3_ext_needs_power (n : Nat) (sk : Bool) (d : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (h : s.pistonSignal p d = false) : ((triggerEvent (n + 1) (.piston sk d e) p 0 b1).run s).1 = false := by
  rw [triggerEvent.eq_2]
  simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, h]

/-- B4 (G). A retraction event (b0 = 1 or 2) does nothing and reports failure if the piston is powered when it runs
    (it only re-sets the extended state). -/
theorem b4_ret_needs_no_power (n : Nat) (sk : Bool) (d : Dir) (e : Bool) (p : Pos) (b0 b1 : Nat) (s : St)
    (hb : b0 = 1 ∨ b0 = 2) (h : s.pistonSignal p d = true) :
    ((triggerEvent (n + 1) (.piston sk d e) p b0 b1).run s).1 = false := by
  rw [triggerEvent.eq_2]
  rcases hb with rfl | rfl <;>
  simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, h, discard,
    Functor.mapConst, StateT.map] <;>
  (cases setBlock n Site.pistonRecheck p (BS.piston sk d true) 2 512 s; rfl)


/-! ## B5. Power cones with any number of sources -/

/-- offsets (from the output cell b = e − g of a powered observer at e facing g) of the pistons it can power. -/
def obsOff : List Pos := o :: P 0 (-1) 0 :: rsOff

theorem signal_pos (b : BS) (d : Dir) (h : b.signal d ≠ 0) : b = .redstoneBlock ∨ b = .observer d true := by
  cases b <;> simp [BS.signal] at h ⊢
  rename_i f pw; cases pw <;> simp at h ⊢; exact h

theorem cond_signal (b : BS) (d : Dir) (h : b.conductor = true) : b.signal d = 0 := by
  cases b <;> simp_all [BS.conductor, BS.signal]

/-- what makes `hasSignal q d` true: a redstone block at q, a powered observer at q facing d, or a conductor at q
    next to a powered observer whose back faces q. -/
theorem hasSignal_cases (s : St) (q : Pos) (d : Dir) (h : s.hasSignal q d = true) :
    s.get q = .redstoneBlock ∨ s.get q = .observer d true ∨
    ((s.get q).conductor = true ∧ ∃ e', s.get (q.rel e') = .observer e' true) := by
  by_cases hs : (s.get q).signal d = 0
  · have hq := h
    simp only [St.hasSignal, St.signalAt, hs, Nat.zero_max, decide_eq_true_eq] at hq
    split at hq
    · rename_i hc
      have hd : s.directSignalTo q ≠ 0 := by omega
      have : ∃ e', (s.get (q.rel e')).directSignal e' ≠ 0 :=
        Classical.byContradiction fun hn => hd (fold_zero _ _ (fun e' => Classical.byContradiction fun h' => hn ⟨e', h'⟩))
      obtain ⟨e', he'⟩ := this
      exact Or.inr (Or.inr ⟨hc, e', g30_strong_power _ _ he'⟩)
    · omega
  · rcases signal_pos _ _ hs with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

theorem mem_obsOff_of_rs {x : Pos} (h : x ∈ rsOff) : x ∈ obsOff := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- B5 (G). Exact power locality in any world: every powered piston p (p not a conductor and emitting nothing)
    lies in the 11-cell cone of a redstone block, or in the 13-offset cone (output cell, the cell below it, and
    the 11-cell cone of the output cell) of a powered observer. -/
theorem b5_cone (s : St) (p : Pos) (f : Dir) (hpc : (s.get p).conductor = false) (hpe : ∀ e, (s.get p).signal e = 0)
    (h : s.pistonSignal p f = true) :
    ∃ e, (s.get e = .redstoneBlock ∧ off e p ∈ rsOff) ∨ (∃ g, s.get e = .observer g true ∧ off (e.rel g.opp) p ∈ obsOff) := by
  simp only [St.pistonSignal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨d, -, -, hd⟩ | hd) | ⟨d, -, hdd, hd⟩
  · rcases hasSignal_cases s _ _ hd with h1 | h1 | ⟨-, e', he'⟩
    · exact ⟨p.rel d, Or.inl ⟨h1, by rw [off_of_rel]; cases d <;> decide⟩⟩
    · exact ⟨p.rel d, Or.inr ⟨d, h1, by rw [rel_opp_back, off_self]; exact List.mem_cons_self⟩⟩
    · refine ⟨(p.rel d).rel e', Or.inr ⟨e', he', ?_⟩⟩
      rw [rel_opp_back, off_of_rel]; apply mem_obsOff_of_rs; cases d <;> decide
  · exfalso
    rcases hasSignal_cases s _ _ hd with h1 | h1 | ⟨h1, -⟩
    · have := hpe .down; rw [h1] at this; simp [BS.signal] at this
    · have := hpe .down; rw [h1] at this; simp [BS.signal] at this
    · rw [hpc] at h1; cases h1
  · rcases hasSignal_cases s _ _ hd with h1 | h1 | ⟨-, e', he'⟩
    · refine ⟨(p.up).rel d, Or.inl ⟨h1, ?_⟩⟩
      rw [off_of_uprel]; cases d <;> first | decide | exact absurd hdd (by decide)
    · refine ⟨(p.up).rel d, Or.inr ⟨d, h1, ?_⟩⟩
      rw [rel_opp_back, off_up]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · refine ⟨((p.up).rel d).rel e', Or.inr ⟨e', he', ?_⟩⟩
      rw [rel_opp_back, off_of_uprel]; apply mem_obsOff_of_rs
      cases d <;> first | decide | exact absurd hdd (by decide)

/-! ## B6. Counting: powered pistons ≤ 13 · emitters -/

def shiftBy (c v : Pos) : Pos := ⟨c.x + v.x, c.y + v.y, c.z + v.z⟩

theorem shiftBy_off (c p : Pos) : shiftBy c (off c p) = p := by cases p; simp [shiftBy, off]; omega

def coneCells (s : St) (e : Pos) : List Pos :=
  match s.get e with
  | .redstoneBlock => rsOff.map (shiftBy e)
  | .observer g true => obsOff.map (shiftBy (e.rel g.opp))
  | _ => []

theorem coneCells_len (s : St) (e : Pos) : (coneCells s e).length ≤ 13 := by
  unfold coneCells; split <;> simp [rsOff, obsOff]

theorem nodup_len_le : ∀ (l₁ l₂ : List Pos), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => by simp
  | a :: t, l₂, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l₂ := hs a List.mem_cons_self
    have ht : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun e => hn.1 (by rw [← e]; exact hx))).2 (hs x (List.mem_cons_of_mem _ hx))
    have := nodup_len_le t (l₂.erase a) hn.2 ht
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem flat_len (s : St) : ∀ E : List Pos, (E.flatMap (coneCells s)).length ≤ 13 * E.length
  | [] => by simp
  | e :: E => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := coneCells_len s e; have := flat_len s E; omega

/-- B6 (G). Counting form of power locality: if every emitter (redstone block or powered observer) of the world is
    in the list E, then any duplicate-free list of powered pistons has length ≤ 13·|E|. (Sharper per source:
    11 for a redstone block, 10 for an observer, round-3 facts 1-2.) -/
theorem b6_count (s : St) (Lp E : List Pos) (hnd : Lp.Nodup)
    (hpow : ∀ p ∈ Lp, (∃ f, s.pistonSignal p f = true) ∧ (s.get p).conductor = false ∧ ∀ e, (s.get p).signal e = 0)
    (hE : ∀ e, (s.get e = .redstoneBlock ∨ ∃ g, s.get e = .observer g true) → e ∈ E) :
    Lp.length ≤ 13 * E.length := by
  refine Nat.le_trans (nodup_len_le Lp _ hnd fun p hp => ?_) (flat_len s E)
  obtain ⟨⟨f, hf⟩, hc, hs⟩ := hpow p hp
  obtain ⟨e, he⟩ := b5_cone s p f hc hs hf
  refine List.mem_flatMap.2 ⟨e, ?_, ?_⟩
  · rcases he with ⟨h1, -⟩ | ⟨g, h1, -⟩
    · exact hE e (Or.inl h1)
    · exact hE e (Or.inr ⟨g, h1⟩)
  · unfold coneCells
    rcases he with ⟨h1, h2⟩ | ⟨g, h1, h2⟩
    · rw [h1]; exact List.mem_map.2 ⟨_, h2, shiftBy_off _ _⟩
    · rw [h1]; exact List.mem_map.2 ⟨_, h2, shiftBy_off _ _⟩

/-! ## B7-B9. Phase discipline -/

/-- B7 (G). Block entities are created only in the event phase: phase 1 leaves the heap untouched, phase 3 keeps
    its size (in scope, from a valid state). -/
theorem b7_creation_only_ph2 (n : Nat) (s : St) :
    (ph1 n s).bes = s.bes ∧ (Inv s → MvOK s → (ph3 n s).oos = none → (ph3 n s).bes.size = s.bes.size) :=
  ⟨(UM.Speed.blockTicksPhase_sq n s trivial).1, fun hI hM ho => (UM.Facts5.ph3_Ph n s hI hM ho).size⟩

/-- B8 (G). Phase 1 (block ticks: observers, lamps, and their update cascades) moves nothing: the block-entity
    heap and every live block entity are unchanged, a moving cell stays the same, and any other cell changes only
    by a state toggle of an observer / lamp / note block / trapdoor or by turning an air / head / piston cell into
    air. -/
theorem b8_ph1_quiet (n : Nat) (s : St) :
    (ph1 n s).bes = s.bes ∧ (∀ p, (ph1 n s).beAt p = s.beAt p) ∧
    (∀ p, (s.world p).isMoving = true → (ph1 n s).world p = s.world p) ∧ (∀ p, CR (s.world p) ((ph1 n s).world p)) := by
  have h := UM.Speed.blockTicksPhase_sq n s trivial
  exact ⟨h.1, h.2.1, fun p hm => CR_from_moving (h.2.2 p) hm, h.2.2⟩

/-- B9 (G). Phase 3 (block entities) only lands blocks: a cell that is moving at the end was the same moving cell
    before; a moving cell changes only when its live block entity, with progress ≥ 2, lands it (as a quiet image of the
    carried block, not moving); every other cell changes only quietly (CR). -/
theorem b9_ph3_lands (n : Nat) (s : St) (hI : Inv s) (hM : MvOK s) (ho : (ph3 n s).oos = none) :
    let s' := ph3 n s
    (∀ p, (s'.world p).isMoving = true → s.world p = s'.world p) ∧
    (∀ p, (s.world p).isMoving = false → CR (s.world p) (s'.world p)) ∧
    (∀ p, (s.world p).isMoving = true → s'.world p = s.world p ∨
      ∃ id, s.beMap p = some id ∧ (s.bes[id]!).removed = false ∧ 2 ≤ (s.bes[id]!).progress ∧
        CR (s.bes[id]!).moved (s'.world p) ∧ (s'.world p).isMoving = false) := by
  have h := UM.Facts5.ph3_Ph n s hI hM ho
  exact ⟨h.c1, h.c2, h.c3⟩


/-! ## B10. No new power source during the event phase -/

/-- B10 (G). In the block-event phase without a 0-tick placement, every cell holding an emitter (redstone block or
    powered observer) at the end already held one at the start: sources only disappear (they get pushed and become
    moving blocks) and never appear. So the set of sources available to the extensions of one tick is fixed at the
    start of the phase. -/
theorem b10_no_new_emitter (n : Nat) (s : St) (hnz : zeroTicks (ph2 n s) = zeroTicks s) (p : Pos)
    (h : emitB ((ph2 n s).world p) = true) : emitB (s.world p) = true := by
  rcases (re_phase2 n s).2 p h with h1 | h1
  · exact h1
  · exact absurd hnz h1

end UM.Facts6

#print axioms UM.Facts6.b1_pot_le
#print axioms UM.Facts6.b2_transient
#print axioms UM.Facts6.b3_ext_needs_power
#print axioms UM.Facts6.b4_ret_needs_no_power
#print axioms UM.Facts6.b5_cone
#print axioms UM.Facts6.b6_count
#print axioms UM.Facts6.b7_creation_only_ph2
#print axioms UM.Facts6.b8_ph1_quiet
#print axioms UM.Facts6.b9_ph3_lands
#print axioms UM.Facts6.b10_no_new_emitter
