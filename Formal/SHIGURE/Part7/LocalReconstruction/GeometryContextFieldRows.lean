import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRecords

/-! # Typed finite rows at a single context (Example 22.2b)

## Implementation notes

The three type declarations determine the domains of the predicate
tables. A table on points of arbitrary types would have to impose a
separate condition fixing every inactive entry. Here `ContextFields.answer`
supplies the negative answers outside the declared domains. The extension
has its own type and point, independent of all three domains.

At a context name we retain the original predicate and extension tables
from `Entries.rows`. The declaration layer has already supplied the three
type names. This restriction makes sense before imposing any record laws.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

namespace ContextFields

/-- Example 22.2b. Read each type separately, then one bit per support and
Atom pair, axis or observable. The extension uses its own two rows. -/
def rows (A : Type u) : Rows (ContextFields A) :=
  let name := Rows.point (Type u)
  let fields := (name.pair (name.pair name)).next
    (V := fun p => (p.1 × A → Prop) × (p.2.1 → Prop) × (p.2.2 → Prop))
    (fun p => (Rows.entries fun _ : p.1 × A => Prop).pair
      ((Rows.entries fun _ : p.2.1 => Prop).pair (Rows.entries fun _ : p.2.2 => Prop)))
  (fields.pair Selection.rows).pack
    { toFun := fun p => ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2,
        fun x a => p.1.2.1 (x, a), p.1.2.2.1, p.1.2.2.2, p.2⟩
      invFun := fun c => (⟨(c.Support, c.Axis, c.Observable),
        (fun p => c.supports p.1 p.2), c.axes, c.observables⟩, c.extension)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {A : Type u}

/-- The typed rows leave no free answer at a point of a different type.
This applies also to a proposed extension point. -/
theorem inactive (c : ContextFields A) (T : Type u) (x : T) :
    (T ≠ c.Support → ∀ a, ¬ c.answer (.support T x a)) ∧
    (T ≠ c.Axis → ¬ c.answer (.axis T x)) ∧
    (T ≠ c.Observable → ¬ c.answer (.observable T x)) ∧
    (T ≠ c.extension.Carrier → ¬ c.answer (.extension T x)) :=
  ⟨fun h _ p => h p.choose, fun h p => h p.choose, fun h p => h p.choose,
    fun h p => h (congrArg Selection.Carrier ((c.extension_iff ⟨T, x⟩).mp p))⟩

/-- The individual primitive questions detect equality on every finite
support of two independent context tables. -/
theorem rows_eq_iff (s t : (rows A).Data) :
    s = t ↔ ∀ q, ((rows A).assemble s).answer q ↔ ((rows A).assemble t).answer q :=
  (rows A).assemble.injective.eq_iff.symm.trans (eq_iff _ _)

end ContextFields

namespace Entries

variable {L : Type u} {D : Declarations.{u,v} L}

/-- Restrict the declared types, the original realization readings and
the independent extension tables to one context name. -/
def fieldRows (t : (rows D).Data) (c : D.Ctx) : (ContextFields.rows D.Atom).Data :=
  let r : (Realization.readings D.Atom D.real).Data := t.2.2.2.1
  (⟨(Tables.read fun _ => D.real.Support c, Tables.read fun _ => D.real.Axis c,
      Tables.read fun _ => D.real.Observable c),
    r.1 c, r.2.1 c, r.2.2 c⟩, t.2.1.2.1 c)

/-- Example 22.2b. Restriction of arbitrary local data commutes with
assembly of the complete context, including its extension. -/
theorem assemble_fieldRows (t : (rows D).Data) (c : D.Ctx) :
    (ContextFields.rows D.Atom).assemble (fieldRows t c) = ((rows D).assemble t).fields c :=
  rfl

/-- Reading the assembled fields recovers exactly the original restricted
tables, including all negative predicate entries. -/
theorem read_fields (t : (rows D).Data) (c : D.Ctx) :
    (ContextFields.rows D.Atom).assemble.symm (((rows D).assemble t).fields c) =
      fieldRows t c := by
  rw [← assemble_fieldRows, Equiv.symm_apply_apply]

/-- A candidate table matches this context exactly when it agrees on all
primitive questions. The candidate may use different carrier types. -/
theorem fieldRows_eq_iff (t : (rows D).Data) (c : D.Ctx) (s : (ContextFields.rows D.Atom).Data) :
    fieldRows t c = s ↔ ∀ q, (((rows D).assemble t).fields c).answer q ↔
      ((ContextFields.rows D.Atom).assemble s).answer q := by
  rw [ContextFields.rows_eq_iff, assemble_fieldRows]

end Entries

end SHIGURE.Reconstruction.Geometry
