import UM.Speed.P2RetDec
import UM.Speed.P3Beta

namespace UM.Speed.Ret
open UM UM.Speed

/-- every live block entity knows its position. -/
def GP (t : St) : Prop := ∀ q be, t.beAt q = some be → be.pos = q
/-- every live block entity sits on a moving cell. -/
def GM (t : St) : Prop := ∀ q, t.beAt q ≠ none → (t.world q).isMoving = true
def Sz (t : St) : Prop := ∀ q id, t.beMap q = some id → id < t.bes.size
def MO (t : St) : Prop := ∀ id, id < t.bes.size → (t.bes[id]!.moved).isMoving = false

structure GS (t : St) : Prop where
  gp : GP t
  gm : GM t
  sz : Sz t
  mo : MO t

/-- bookkeeping relation: the heap keeps its size and its `moved` fields, the map only loses entries. -/
def Rm (a b : St) : Prop :=
  b.bes.size = a.bes.size ∧ (∀ q, b.beMap q = none ∨ b.beMap q = a.beMap q) ∧
    ∀ id, id < a.bes.size → b.bes[id]!.moved = a.bes[id]!.moved

theorem Rm.refl (a : St) : Rm a a := ⟨rfl, fun _ => Or.inr rfl, fun _ _ => rfl⟩
theorem Rm.trans {a b c : St} (h1 : Rm a b) (h2 : Rm b c) : Rm a c := by
  refine ⟨h2.1.trans h1.1, fun q => ?_, fun id hid => ?_⟩
  · rcases h2.2.1 q with h | h
    · exact Or.inl h
    · rcases h1.2.1 q with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
  · rw [h2.2.2 id (by rw [h1.1]; exact hid), h1.2.2 id hid]

theorem Rm.sz {a b : St} (h : Rm a b) (ha : Sz a) : Sz b := by
  intro q id hq
  rcases h.2.1 q with h' | h'
  · rw [h'] at hq; cases hq
  · rw [h'] at hq; rw [h.1]; exact ha q id hq

theorem Rm.mo {a b : St} (h : Rm a b) (ha : MO a) : MO b := by
  intro id hid
  rw [h.1] at hid
  rw [h.2.2 id hid]; exact ha id hid

theorem qx_rm {a b : St} (h : X.Qx a b) : Rm a b := by
  refine ⟨by rw [h.1.1], fun q => ?_, fun id _ => by rw [h.1.1]⟩
  rcases h.2.2 q with h' | ⟨h', _⟩
  · exact Or.inr h'
  · exact Or.inl h'

theorem GS_of_inv {s : St} (h : Inv s) : GS s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q be hq
    unfold St.beAt at hq
    cases hm : s.beMap q with
    | none => simp [hm] at hq
    | some id =>
      simp only [hm] at hq
      by_cases hr : s.bes[id]!.removed = true
      · simp [hr] at hq
      · have hr' : s.bes[id]!.removed = false := by simpa using hr
        simp [hr'] at hq
        rw [← hq]; exact (h.mapLive q id hm hr').1
  · intro q hq
    unfold St.beAt at hq
    cases hm : s.beMap q with
    | none => simp [hm] at hq
    | some id =>
      simp only [hm] at hq
      by_cases hr : s.bes[id]!.removed = true
      · simp [hr] at hq
      · have hr' : s.bes[id]!.removed = false := by simpa using hr
        exact (h.mapLive q id hm hr').2.1
  · exact fun q id hq => h.mapSize q id hq
  · exact fun id hid => h.movedOK id hid

/-- cascade-like step that may in addition clear the block entity at `c`. -/
def Qy (c : Pos) (a b : St) : Prop :=
  (∀ q, CR (a.world q) (b.world q)) ∧ (∀ q, q ≠ c → b.beAt q = a.beAt q) ∧
    (b.beAt c = none ∨ b.beAt c = a.beAt c) ∧ Rm a b

theorem Qy.of_Qx (c : Pos) {a b : St} (h : X.Qx a b) : Qy c a b :=
  ⟨h.1.2.2, fun q _ => h.1.2.1 q, Or.inr (h.1.2.1 c), qx_rm h⟩

theorem Qy.trans {c : Pos} {a b d : St} (h1 : Qy c a b) (h2 : Qy c b d) : Qy c a d := by
  refine ⟨fun q => CR_trans (h1.1 q) (h2.1 q), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq), ?_, h1.2.2.2.trans h2.2.2.2⟩
  rcases h2.2.2.1 with h | h
  · exact Or.inl h
  · rcases h1.2.2.1 with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')

theorem Qy.gs {c : Pos} {a b : St} (h : Qy c a b) (ha : GS a) : GS b := by
  refine ⟨?_, ?_, h.2.2.2.sz ha.sz, h.2.2.2.mo ha.mo⟩
  · intro q be hq
    by_cases hqc : q = c
    · subst hqc
      rcases h.2.2.1 with h' | h'
      · rw [h'] at hq; cases hq
      · rw [h'] at hq; exact ha.gp q be hq
    · rw [h.2.1 q hqc] at hq; exact ha.gp q be hq
  · intro q hq
    have hmv : ∀ q, a.beAt q ≠ none → (b.world q).isMoving = true := by
      intro q hq'
      rw [← CR_isMoving (h.1 q)]; exact ha.gm q hq'
    by_cases hqc : q = c
    · subst hqc
      rcases h.2.2.1 with h' | h'
      · exact absurd h' hq
      · exact hmv q (by rw [← h']; exact hq)
    · exact hmv q (by rw [← h.2.1 q hqc]; exact hq)

end UM.Speed.Ret
