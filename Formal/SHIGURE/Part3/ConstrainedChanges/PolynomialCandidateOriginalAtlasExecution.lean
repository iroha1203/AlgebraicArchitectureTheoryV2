import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFramedAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlasOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeExecutionIso

/-! # Recovering the whole execution from the prescribed affine tests

## Implementation notes

The matrix square compares the decoded rectangular maps across the
two actual vertex transitions. We first recover the native diagram
including its transitions, then use the same descent counit on the
quotient by the named paths. No second choice of charts is involved.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- Recover the genuine overlap matrix equations from the actual
mixed maps, for every generator and source sort. -/
theorem originalExplicitAtlas_overlap (e : P.shape.Edge) :
    ∀ s, (A.originalExplicitAtlas law U tests).matrixOverlap e s := by
  let D := A.originalExplicitAtlas law U tests
  have valid : D.nativeDiagram.Laws :=
    (A.originalExplicitAtlas_native law U tests).symm ▸ A.actualHomAtlas_laws (affineAtlasCover U) law
  exact (D.matrixOverlap_iff_mixedCompatible e).mpr (valid.edge e)

/-- Descent of equal local diagrams is independent of the proofs of the laws. -/
private theorem same_descent {X : Scheme.{u}} {cover : FppfCover.{u,u} X}
    {D E : PolynomialCandidateLocalDiagram P cover} (h : D = E) (d : D.Laws) (e : E.Laws) :
    D.descendedDiagram d = E.descendedDiagram e := by
  cases h
  rfl

/-- The evaluation defined by the matrix overlap agrees with the
descent of the actual native pullbacks on this cover. -/
theorem originalExplicitAtlas_execution :
    (A.originalExplicitAtlas law U tests).executionOfMatrices (A.originalExplicitAtlas_overlap law U tests) =
      (A.actualHomAtlas (affineAtlasCover U)).descendedDiagram (A.actualHomAtlas_laws (affineAtlasCover U) law) := by
  unfold ExplicitAffineAtlas.executionOfMatrices ExplicitAffineAtlas.execution
  exact same_descent (A.originalExplicitAtlas_native law U tests) _ _

/-- Effective evaluation recovers the independently given action on all
arrows of the original execution, including every named relation. -/
def originalExplicitAtlas_executionIso :
    (A.originalExplicitAtlas law U tests).executionOfMatrices (A.originalExplicitAtlas_overlap law U tests) ≅
      A.originalExecution law :=
  eqToIso (A.originalExplicitAtlas_execution law U tests) ≪≫
    A.actualHomAtlas_executionIso (affineAtlasCover U) law

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
