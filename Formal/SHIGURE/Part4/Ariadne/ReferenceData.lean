import Formal.SHIGURE.Part4.Ariadne.ReferencePath
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Core reselection and reference operations in Setting 11.1

## Implementation notes

A choice specifies the original arrows and two levels of automorphisms.
Its reference arrows, strong properties and kernel transport are derived.
Keeping bijectivity of transport separate permits testing the construction
before imposing that extra hypothesis.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

/-- Original operations and their specified core reselections and lifts. -/
structure Selection (p : E ⥤ B) (q : B ⥤ D) (X : V → E) where
  /-- The original edge family. -/
  original : Operations X
  /-- Strong lifting over the composite. -/
  strong : ∀ e, Strong (p ⋙ q) (original e)
  /-- Strong lifting of the projected operations. -/
  projected : ∀ e, Strong q (p.map (original e))
  /-- Chosen core automorphism at the target. -/
  core : ∀ e : Edge V, Vertical q (p.obj (X e.2.1))
  /-- Reference lift at the target. -/
  lift : ∀ e : Edge V, Vertical (p ⋙ q) (X e.2.1)
  /-- The lift is over the specified reselection. -/
  over : ∀ e, projection p q _ (lift e) = core e
  /-- Commutativity only in the projection kernel. -/
  comm : ∀ x, IsMulCommutative (Vertical p (X x))

namespace Selection
variable (R : Selection p q X)

/-- The reference operations postcompose the original ones by the lifts. -/
def base : Operations X := fun e => R.original e ≫ arrow (R.lift e)

/-- The first projection is exactly the reselected operation. -/
theorem base_map (e : Edge V) :
    p.map (R.base e) = p.map (R.original e) ≫ arrow (R.core e) := by
  rw [base, p.map_comp, ← R.over, projection_arrow]

/-- Reselection preserves strong lifting over the composite. -/
theorem base_strong (e : Edge V) : Strong (p ⋙ q) (R.base e) :=
  Strong.comp (R.strong e) (Strong.iso _ (R.lift e).val)

/-- The first projection remains strong over the lower functor. -/
theorem base_projected (e : Edge V) : Strong q (p.map (R.base e)) := by
  rw [R.base_map]
  exact Strong.comp (R.projected e) (Strong.iso _ (R.core e).val)

/-- The actual reference path. -/
def path (a : Path x y) := Operations.path R.base a

/-- A one-edge reference path recovers exactly the specified base operation. -/
theorem path_edge (e : x ⟶ y) : R.path e.toPath = R.base ⟨x, y, e⟩ :=
  Operations.path_edge R.base e

/-- Strong lifting over the composite for reference paths. -/
theorem strong_path (a : Path x y) : Strong (p ⋙ q) (R.path a) :=
  Operations.path_strong _ R.base_strong a

/-- Strong lifting for projected reference paths. -/
theorem projected_path (a : Path x y) : Strong q (p.map (R.path a)) :=
  Operations.projected_strong _ R.base_projected a

/-- Strong lifting at the first projection for kernel transport. -/
theorem first (a : Path x y) : Strong p (R.path a) :=
  Strong.first (R.strong_path a) (R.projected_path a)

end Selection
end SHIGURE.Ariadne
