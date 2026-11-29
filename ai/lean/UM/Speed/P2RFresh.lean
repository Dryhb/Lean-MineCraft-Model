import UM.Speed.P2Shadow
import UM.Speed.InvSlimeB
import UM.Speed.P2Ret
namespace UM.Speed
open UM

/-- a fresh (index ≥ t.bes.size) non-source block entity with direction dir exists in s. -/
def Fresh (t : St) (dir : Dir) (s : St) : Prop :=
  ∃ id, t.bes.size ≤ id ∧ ∃ be, s.bes[id]? = some be ∧ be.source = false ∧ be.dir = dir

theorem Fresh.rb {t a b : St} {dir : Dir} (h : Fresh t dir a) (r : RB a b) : Fresh t dir b := by
  obtain ⟨id, hge, be, hbe, hs, hd⟩ := h
  have hlt : id < a.bes.size := (Array.getElem?_eq_some_iff.1 hbe).1
  have hb : a.bes[id]! = be := by simp [getElem!_def, hbe]
  have hf := r.2 id hlt
  rw [hb] at hf
  have hlt' : id < b.bes.size := Nat.lt_of_lt_of_le hlt r.1
  refine ⟨id, hge, b.bes[id]!, by simp [getElem!_def, Array.getElem?_eq_getElem hlt'], ?_, ?_⟩
  · rw [hf.2.2.2.2]; exact hs
  · rw [hf.2.2.1]; exact hd

theorem rb_wr (s : St) (p : Pos) (st : BS) : RB s (wr s p st) := rbx_same rfl

/-- one push-loop step: RB, and it creates a fresh non-source BE with direction dir. -/
theorem pushBody_fresh (dir pd : Dir) (ext : Bool) (x : Pos × BS) (rem : List Pos) (t s : St) (hts : RB t s) :
    RB t ((pushBody dir pd ext x rem).run s).2 ∧ Fresh t dir ((pushBody dir pd ext x rem).run s).2 := by
  obtain ⟨pos, shape⟩ := x
  let s1 := wr s (pos.rel pd) (BS.moving false dir)
  let r2 := (newBE (pos.rel pd) (BS.moving false dir) shape dir ext false).run s1
  have e : ((pushBody dir pd ext (pos, shape) rem).run s).2 = ((setBlockEntity r2.1).run r2.2).2 := rfl
  have h1 : RB t s1 := rbx_trans _ _ _ hts (rb_wr _ _ _)
  have h2 : RB t r2.2 := rbx_trans _ _ _ h1 (rbx_newBE _ _ _ _ _ _ s1)
  have hfr : Fresh t dir r2.2 := by
    let nb : BE := { pos := pos.rel pd, cached := .moving false dir, moved := shape, dir := dir, extending := ext, source := false }
    refine ⟨s1.bes.size, h1.1, nb, ?_, rfl, rfl⟩
    show (s1.bes.push _)[s1.bes.size]? = _
    simp; rfl
  rw [e]
  exact ⟨rbx_trans _ _ _ h2 (rbx_setBlockEntity _ _), hfr.rb (rbx_setBlockEntity _ _)⟩

theorem pushLoop_fresh (dir pd : Dir) (ext : Bool) (t : St) :
    ∀ (l : List (Pos × BS)) (rem : List Pos) (s : St), RB t s →
      RB t ((forIn l rem (pushBody dir pd ext)).run s).2 ∧
      ((l ≠ [] ∨ Fresh t dir s) → Fresh t dir ((forIn l rem (pushBody dir pd ext)).run s).2) := by
  intro l
  induction l with
  | nil => intro rem s h; exact ⟨h, fun h' => h'.resolve_left (by simp)⟩
  | cons x l ih =>
    intro rem s h
    obtain ⟨hr, hf⟩ := pushBody_fresh dir pd ext x rem t s h
    have key : ((forIn (x :: l) rem (pushBody dir pd ext)).run s).2 =
        ((match ((pushBody dir pd ext x rem).run s).1 with
          | .done b => pure b | .yield b => forIn l b (pushBody dir pd ext)).run ((pushBody dir pd ext x rem).run s).2).2 := by
      rw [List.forIn_cons]; rfl
    rw [key]
    cases hb : ((pushBody dir pd ext x rem).run s).1 with
    | done b => exact ⟨hr, fun _ => hf⟩
    | yield b =>
      obtain ⟨a1, a2⟩ := ih b _ hr
      exact ⟨a1, fun _ => a2 (Or.inr hf)⟩

theorem rb_mbTail (p : Pos) (dir : Dir) (sticky ext : Bool) (entries : List (Pos × BS)) (removed : List Pos) :
    Pres RB (mbTail p dir sticky ext entries removed) := by
  have hw : ∀ q st, Pres RB (modify (fun s => wr s q st) : M Unit) := fun q st => pres_modify (fun s => rb_wr s q st)
  have hjp : ∀ (u : Unit) (rem : List Pos), Pres RB (match hmIterOrder entries rem with
      | none => (pure false : M Bool)
      | some order => do
        forIn order PUnit.unit fun x __s =>
          match x with
          | (pos, snd) => do
            modify fun s => wr s pos BS.air
            pure (ForInStep.yield PUnit.unit)
        pure true) := by
    intro _ rem
    split
    · exact pres_pure rbx_refl _
    · refine pres_bind rbx_trans (pres_forIn_list rbx_refl rbx_trans _ _ (fun x _ => ?_)) (fun _ => pres_pure rbx_refl _)
      obtain ⟨pos, _⟩ := x
      exact pres_bind rbx_trans (hw _ _) (fun _ => pres_pure rbx_refl _)
  unfold mbTail
  split
  · exact pres_bind rbx_trans (hw _ _) (fun _ => pres_bind rbx_trans (rbx_newBE _ _ _ _ _ _)
      (fun _ => pres_bind rbx_trans (rbx_setBlockEntity _) (fun _ => hjp () _)))
  · exact hjp () _

theorem mbCore_fresh (p : Pos) (dir : Dir) (sticky ext : Bool) (r : RSt) (t : St) (hne : r.toPush ≠ []) :
    RB t ((mbCore p dir sticky ext r).run t).2 ∧ Fresh t dir ((mbCore p dir sticky ext r).run t).2 := by
  let pd := if ext then dir else dir.opp
  let ent := r.toPush.zip (r.toPush.map t.get)
  have e : (mbCore p dir sticky ext r).run t =
      (mbTail p dir sticky ext ent ((forIn ent.reverse ([] : List Pos) (pushBody dir pd ext)).run t).1).run
        ((forIn ent.reverse ([] : List Pos) (pushBody dir pd ext)).run t).2 := rfl
  have hent : ent.reverse ≠ [] := by
    intro h
    have : ent = [] := List.reverse_eq_nil_iff.1 h
    apply hne
    cases hr : r.toPush with
    | nil => rfl
    | cons a l => simp [ent, hr] at this
  obtain ⟨h1, h2⟩ := pushLoop_fresh dir pd ext t ent.reverse [] t (rbx_refl t)
  have hr := rb_mbTail p dir sticky ext ent ((forIn ent.reverse ([] : List Pos) (pushBody dir pd ext)).run t).1
    ((forIn ent.reverse ([] : List Pos) (pushBody dir pd ext)).run t).2
  rw [e]
  exact ⟨rbx_trans _ _ _ h1 hr, (h2 (Or.inl hent)).rb hr⟩

theorem Fresh.mono {t t' : St} {dir : Dir} {x : St} (h : t.bes.size ≤ t'.bes.size) (f : Fresh t' dir x) :
    Fresh t dir x := by
  obtain ⟨id, hge, rest⟩ := f; exact ⟨id, Nat.le_trans h hge, rest⟩

theorem Fresh.of_bes {t a b : St} {dir : Dir} (h : b.bes = a.bes) (f : Fresh t dir a) : Fresh t dir b := by
  obtain ⟨id, hge, be, hbe, rest⟩ := f; exact ⟨id, hge, be, by rw [h]; exact hbe, rest⟩

/-- the retraction prefix (head finish, base to moving + its BE, neighbour updates) never shrinks the heap. -/
theorem rb_retPrefix (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) (s : St) :
    RB s ((Ret.retP3 n sticky dir p).run ((Ret.retP2b sticky dir p b1).run ((Ret.retP2a n sticky dir p).run
      ((Ret.retA n dir p).run s).2).2).2).2 := by
  have E := engBx n
  have hA : RB s ((Ret.retA n dir p).run s).2 := by
    unfold Ret.retA
    refine pres_bind rbx_trans (rbx_getBE _) (fun o => ?_) s
    cases o
    · exact pres_pure rbx_refl _
    · exact E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
  have hB : ∀ t, RB t ((Ret.retP2a n sticky dir p).run t).2 := fun t => pres_discard (E.1 _ _ _ _ _) t
  have hC : ∀ t, RB t ((Ret.retP2b sticky dir p b1).run t).2 := fun t =>
    pres_bind rbx_trans (rbx_newBE _ _ _ _ _ _) (fun _ => rbx_setBlockEntity _) t
  have hD : ∀ t, RB t ((Ret.retP3 n sticky dir p).run t).2 := fun t =>
    pres_bind rbx_trans (E.2.2.2.2.2.2.2.1 _ _) (fun _ => E.2.2.2.2.2.2.2.2.1 _ _ _ _) t
  exact rbx_trans _ _ _ hA (rbx_trans _ _ _ (hB _) (rbx_trans _ _ _ (hC _) (hD _)))

end UM.Speed
