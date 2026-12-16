import Formal.SHIGURE.Part4.Ariadne.ActiveCategory
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # The initial action model of Proposition 11.5a

## Implementation notes

The external groups remain fixed. Every primitive operation with active
output has an active input, so empty carriers support all the operations.
Using `PEmpty` keeps their universe independent of that of the groups.
Initiality in the whole category lets us form a change to any model before
restricting its target to the regular carriers.
-/

noncomputable section
namespace SHIGURE.Ariadne.Active
open CategoryTheory CategoryTheory.Limits
universe u v w t i j m n a
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {H : Frame K R}

/-- The source of Proposition 11.5a has no active elements, even when the
reference operations have a nonzero face defect. -/
def initialModel (H : Frame K R) : Active H where
  carrier _ := PEmpty.{a + 1}
  action _ := {
    vadd _ b := PEmpty.elim b
    zero_vadd b := PEmpty.elim b
    add_vadd _ _ b := PEmpty.elim b }
  op _ b := PEmpty.elim b
  equivariant := fun _ _ b => PEmpty.elim b
  laws := fun _ b => PEmpty.elim b

/-- Emptiness at each vertex exposes the source condition of Proposition 11.5a. -/
theorem initialModel_carrier_isEmpty (H : Frame K R) (v : V) :
    IsEmpty ((initialModel H).carrier v) :=
  ⟨fun b => PEmpty.elim b⟩

/-- The state arrow of Proposition 11.5a preserves the external groups and
has the empty function at every active sort. -/
def state (M : Active H) : initialModel H ⟶ M where
  app _ b := PEmpty.elim b
  equivariant _ _ b := PEmpty.elim b
  square _ b := PEmpty.elim b

/-- A change from the empty source is determined by its target. -/
theorem eq_state {M : Active H} (f : initialModel H ⟶ M) : f = state M :=
  hom_ext fun v b => (initialModel_carrier_isEmpty H v).elim b

/-- Proposition 11.5a gives an initial object among all primitive action models. -/
def initialModelIsInitial (H : Frame K R) : IsInitial (initialModel H) :=
  IsInitial.ofUniqueHom state fun _ f => eq_state f

/-- The source isomorphism of a comparison in Proposition 11.5a is forced. -/
theorem initialModel_iso_eq_refl (e : initialModel H ≅ initialModel H) :
    e = Iso.refl (initialModel H) :=
  Iso.ext ((initialModelIsInitial H).hom_ext _ _)

/-- The canonical state arrows commute with every target homomorphism. -/
theorem state_comp {M N : Active H} (f : M ⟶ N) : state M ≫ f = state N :=
  eq_state _

/-- For arbitrary changes from the empty source, the comparison square imposes
no further condition on the target homomorphism in Proposition 11.5a. -/
theorem state_square {M N : Active H} (s : initialModel H ⟶ M) (t : initialModel H ⟶ N)
    (e : initialModel H ≅ initialModel H) (f : M ⟶ N) : s ≫ f = e.hom ≫ t :=
  (initialModelIsInitial H).hom_ext _ _

end SHIGURE.Ariadne.Active
