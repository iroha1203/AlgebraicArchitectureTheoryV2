import Formal.SHIGURE.Part3.ConstrainedChanges.PointedCoefficientFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientBase

/-! # Extending a single declaration to the test algebras

## Implementation notes

For every test algebra use the given structure map out of the
coefficient ring. The triangle for algebra homomorphisms supplies
the defining equation for an arrow in the category of elements.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {R : Type u} [CommRing R] {A : Type*} [Category* A] (D : A ⥤ Type v)
    (T : CommAlgCat.{u} R ⥤ A) (d : D.obj (T.obj (CommAlgCat.of R R)))

/-- Construction 8.8. A declaration at the coefficient ring
specifies its entire coefficient diagram for Definition 8.5. -/
def extendDeclaration :
    CommAlgCat.{u} R ⥤ D.Elements where
  obj S := D.elementsMk (T.obj S) (D.map (T.map (coefficientStructureMap S)) d)
  map {S U} f := ⟨T.map f, by
    change D.map (T.map f) (D.map (T.map (coefficientStructureMap S)) d) =
      D.map (T.map (coefficientStructureMap U)) d
    rw [← FunctorToTypes.map_comp_apply, ← T.map_comp, coefficientStructureMap_comp]⟩
  map_id S := Subtype.ext (T.map_id S)
  map_comp f g := Subtype.ext (T.map_comp f g)

/-- The coefficient action of Corollary 8.9 on the underlying
tests is the same functor, with all its original arrows. -/
theorem extendDeclaration_forget :
    extendDeclaration D T d ⋙ CategoryOfElements.π D = T := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
