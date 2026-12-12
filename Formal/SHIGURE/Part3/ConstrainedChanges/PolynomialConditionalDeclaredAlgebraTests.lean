import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAlgebraGroundTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalExtendDeclaration
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestChange

/-! # All algebra tests at one marked coefficient object

## Implementation notes

At the coefficient algebra the structural morphism is the
identity. Use that actual map of the slice to identify the
given sections before extending them to all algebras.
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

/-- Construction 8.8. Lift all test algebras to the coefficient
base of Definition 8.5 using just the original sections over R. -/
def declaredAlgebraTests : CommAlgCat.{u} R ⥤ CoefficientBase P := by
  let a := (algebraGroundTests p).obj (CommAlgCat.of R R)
  let f : a.unop ⟶ Over.mk p := Over.homMk (𝟙 (Spec (.of R))) (by
    change 𝟙 _ ≫ p = Spec.map (𝟙 (CommRingCat.of R)) ≫ p
    rw [Spec.map_id])
  exact extendDeclaration (coefficientDeclarations P) (algebraGroundTests p)
    ((coefficientDeclarations P).map f.op decl)

/-- Corollary 8.9. Every changed model is based on the
original map of affine schemes, including nonflat maps. -/
theorem declaredAlgebraTests_map {X Y : CommAlgCat.{u} R} (g : X ⟶ Y) :
    ((declaredAlgebraTests p decl).map g).val.unop.left =
      ((algebraSpecTests R).map g).unop :=
  algebraGroundTests_map_unop_left p g

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
