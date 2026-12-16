import Mathlib.CategoryTheory.CommSq

/-!
# The mixed square on a common restriction in Definition 10.4

## Implementation notes

The four edges live in the same category after incorporating the
pullback comparisons. Using mathlib's commutative square keeps the
orientation of (10.1) explicit. A common source models the restriction
of a proposed global object to this overlap. It does not assert global
existence from one square.
-/

noncomputable section
namespace SHIGURE.MixedSquare
open CategoryTheory

universe u v
variable {C : Type u} [Category.{v} C] {A B D E : C}

/-- At the four corners use the order (j,b), (j,a), (i,b), (i,a).
The arrows run from j to i and from b to a. -/
structure Edges (A B D E : C) where
  /-- Coefficient transition at j. -/
  right : A ≅ B
  /-- Declaration transition over a. -/
  top : B ≅ E
  /-- Declaration transition over b. -/
  bottom : A ≅ D
  /-- Coefficient transition at i. -/
  left : D ≅ E

namespace Edges
variable (d : Edges A B D E)

/-- Equation (10.1), read after the standard comparisons on the overlap. -/
abbrev Mixed : Prop := CommSq d.right.hom d.bottom.hom d.top.hom d.left.hom

/-- All four identifications are induced by the same source on the overlap. -/
structure Identifications (X : C) where
  /-- Identification at (j,b). -/
  jb : X ≅ A
  /-- Identification at (j,a). -/
  ja : X ≅ B
  /-- Identification at (i,b). -/
  ib : X ≅ D
  /-- Identification at (i,a). -/
  ia : X ≅ E
  /-- The coefficient edge at j is induced. -/
  right : jb.hom ≫ d.right.hom = ja.hom
  /-- The declaration edge at a is induced. -/
  top : ja.hom ≫ d.top.hom = ia.hom
  /-- The declaration edge at b is induced. -/
  bottom : jb.hom ≫ d.bottom.hom = ib.hom
  /-- The coefficient edge at i is induced. -/
  left : ib.hom ≫ d.left.hom = ia.hom

/-- Restricting a simultaneous realization forces the mixed square. -/
theorem mixed_of_identifications {X : C} (h : d.Identifications X) : d.Mixed := by
  constructor
  apply (cancel_epi h.jb.hom).mp
  rw [← Category.assoc, h.right, h.top, ← Category.assoc, h.bottom, h.left]

/-- On the common restriction the starting corner itself gives identifications
exactly when both transports to the opposite corner agree. -/
def identify (h : d.Mixed) : d.Identifications A where
  jb := Iso.refl A
  ja := d.right
  ib := d.bottom
  ia := d.right ≪≫ d.top
  right := Category.id_comp _
  bottom := Category.id_comp _
  top := rfl
  left := h.w.symm

/-- On this overlap the commutative square is the full obstruction. -/
theorem mixed_iff : d.Mixed ↔ ∃ X, Nonempty (d.Identifications X) :=
  ⟨fun h => ⟨A, ⟨d.identify h⟩⟩, fun ⟨_, ⟨h⟩⟩ => d.mixed_of_identifications h⟩

end Edges
end SHIGURE.MixedSquare
