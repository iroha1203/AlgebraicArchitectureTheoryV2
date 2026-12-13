import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDeclaredAlgebraTests

/-! # The initial arrow for the declared coefficients

## Implementation notes

The chosen sections first travel to the algebra over itself.
Compose this arrow with the structure map of any test algebra
to read the original independent object in the new fiber.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k}

open Opposite NativeDecoratedTransport.PolynomialCoefficientPoints

variable {R : Type u} [CommRing R] (p : Spec (.of R) ⟶ Spec (.of k))
    (decl : ∀ i, OriginalExtraCoordinates (P i) (Over.mk p))

/-- Construction 8.8. The arrow taking the original marked
coefficients to the initial algebra of the family. -/
def declaredInitialArrow :
    (coefficientDeclarations P).elementsMk (op (Over.mk p)) decl ⟶
      (declaredAlgebraTests p decl).obj (CommAlgCat.of R R) := by
  let a := (algebraGroundTests p).obj (CommAlgCat.of R R)
  let f : a.unop ⟶ Over.mk p := Over.homMk (𝟙 (Spec (.of R))) (by
    change 𝟙 _ ≫ p = Spec.map (𝟙 (CommRingCat.of R)) ≫ p
    rw [Spec.map_id])
  exact ⟨f.op ≫ (algebraGroundTests p).map (coefficientStructureMap (CommAlgCat.of R R)),
    FunctorToTypes.map_comp_apply _ _ _ _⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
