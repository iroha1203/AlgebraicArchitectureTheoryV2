import Formal.SHIGURE.Part7.LocalReconstruction.GeometryIntersections
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContextFields

/-! # Primitive responses and candidate flags for intersections (Example 22.2b)

## Implementation notes

Even when two names carry the same primitive fields, the selected name
is retained. For every triple, an additional row of point responses and
a bit for each candidate set of responses are read independently.
Acceptance and rejection are checked by individual field tests. These
answers are uniquely determined, so adding them changes neither the
choice of name nor the objects admitted by the common-refinement rule.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.Overlap

/-- One point result per field question and one bit per proposed row.
Neither kind of response is a completed context. -/
@[ext]
structure Probes (A C : Type u) where
  /-- Primitive field answers at each triple of names. -/
  field : C × C × C → ContextFields.Query A → Prop
  /-- Compare to any proposed answers, including candidates not named by the diagram. -/
  flag : C × C × C → (ContextFields.Query A → Prop) → Bool

namespace Probes

variable {A C N : Type u} {E : C → C → Type u}

/-- Primitive tests independent of any operation on the realized contexts. -/
structure Valid (p : Probes A C) (v : C → ContextFields A) (r : Rule C) : Prop where
  /-- Every field is read from the carriers, extension and predicates of the selected name. -/
  points : ∀ t q, p.field t q ↔ (v (r t)).answer q
  /-- A positive answer agrees on every point. -/
  yes : ∀ t a, p.flag t a = true → ∀ q, p.field t q ↔ a q
  /-- A negative answer has an individual distinguishing question. -/
  no : ∀ t a, p.flag t a = false → ∃ q, ¬ (p.field t q ↔ a q)

variable {p : Probes A C} {v : C → ContextFields A} {r : Rule C}

/-- The flag is forced by the primitive responses, for arbitrary candidate bits. -/
theorem Valid.matches_iff (h : p.Valid v r) (t : C × C × C)
    (a : ContextFields.Query A → Prop) :
    p.flag t a = true ↔ ∀ q, (v (r t)).answer q ↔ a q := by
  constructor
  · exact fun e q => (h.points t q).symm.trans (h.yes t a e q)
  · intro e
    cases b : p.flag t a with
    | true => rfl
    | false =>
      obtain ⟨q, hn⟩ := h.no t a b
      exact False.elim (hn ((h.points t q).trans (e q)))

/-- For candidates supplied by original contexts, the compared fields include the
actual extension type and value as well as all three minimal readings. -/
theorem Valid.context_iff (h : p.Valid v r) (t : C × C × C) (w : ContextFields A) :
    p.flag t w.answer = true ↔ v (r t) = w :=
  (h.matches_iff t w.answer).trans (ContextFields.eq_iff _ _).symm

/-- At an injective naming of the context data the field test alone
recovers the graph of the selected name. -/
theorem Valid.name_iff (h : p.Valid v r) (hv : Function.Injective v)
    (t : C × C × C) (z : C) : p.flag t (v z).answer = true ↔ r t = z :=
  (h.context_iff t (v z)).trans hv.eq_iff

/-- Read the canonical point values and compare one bit at a time. -/
def read (v : C → ContextFields A) (r : Rule C) : Probes A C := by
  classical
  exact ⟨fun t => (v (r t)).answer,
    fun t a => decide (∀ q, (v (r t)).answer q ↔ a q)⟩

/-- The canonical reading supplies witnesses for rejection as well as agreement. -/
theorem valid_read (v : C → ContextFields A) (r : Rule C) : (read v r).Valid v r := by
  classical
  refine ⟨fun _ _ => Iff.rfl, fun _ _ h => of_decide_eq_true h, ?_⟩
  intro t a h
  exact not_forall.mp (of_decide_eq_false h)

/-- There is no extra freedom in the chosen field answers or the flags. -/
theorem Valid.eq_read (h : p.Valid v r) : p = read v r := by
  apply Probes.ext
  · funext t q
    exact propext (h.points t q)
  · funext t a
    exact Bool.eq_iff_iff.mpr
      ((h.matches_iff t a).trans ((valid_read v r).matches_iff t a).symm)

/-- Local answers consist solely of queried propositions and bits. -/
def entries (A C : Type u) : Rows (Probes A C) :=
  ((Rows.family fun _ : C × C × C => Rows.entries fun _ : ContextFields.Query A => Prop).pair
    (Rows.family fun _ : C × C × C => Rows.entries fun _ : ContextFields.Query A → Prop =>
      Bool)).pack
    { toFun := fun d => ⟨d.1, d.2⟩
      invFun := fun p => (p.field, p.flag)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Full recovery from a name graph, separate primitive responses and candidate flags.
The check is on the original point values. Both inverse equations include the flags. -/
def rows (d : Coverage N E) (v : C → ContextFields A) :
    Rows {r : Rule C // Overlap.Valid d r} :=
  (((Overlap.rows d).pair (entries A C)).check
    (fun p => p.2.Valid v p.1.val)).pack
    { toFun := fun p => p.val.1
      invFun := fun r => ⟨(r, read v r.val), valid_read v r.val⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.property.eq_read.symm)
      right_inv := fun _ => rfl }

/-- The response at an arbitrary candidate is the actual bit in the finite-table system. -/
theorem slot_iff (d : Coverage N E) (v : C → ContextFields A)
    (t : (rows d v).Data) (x : C × C × C) (w : ContextFields A) :
    (t.val.2.2 x).value w.answer = true ↔ v (((rows d v).assemble t).val x) = w :=
  t.property.context_iff x w

/-- Rejected candidates are witnessed by the stored field answers themselves. -/
theorem failure (d : Coverage N E) (v : C → ContextFields A)
    (t : (rows d v).Data) (x : C × C × C) (w : ContextFields A)
    (h : (t.val.2.2 x).value w.answer = false) :
    ∃ q, ¬ ((t.val.2.1 x).value q ↔ w.answer q) :=
  t.property.no x w.answer h

end Probes

end SHIGURE.Reconstruction.Geometry.Overlap
