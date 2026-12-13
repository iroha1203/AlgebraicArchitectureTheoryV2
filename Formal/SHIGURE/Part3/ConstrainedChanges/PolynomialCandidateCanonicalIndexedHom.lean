import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedNativeHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedMatrixFiber

/-! # Full common-refinement matrix Homs of the original marked groupoid -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k)))

variable (D E : IndexedChartObject (P := P) T) (φ : D.1 ⟶ E.1)

/-- Use the common refinement at the specified index arrow to convert the matrix pin equations of
Definition 8.5 into marked comparisons. -/
private abbrev matrixMarkEquiv := canonicalIndexedMatrixPinEquiv J φ D.2.2 E.2.2

/-- The original marked Hom at each actual index arrow is classified by
the full GLs on its actual common refinement. -/
def canonicalIndexedMarkedHomAt :=
  (matrixMarkEquiv J T D E φ).trans (canonicalIndexedMarkedNativeFiberEquiv J T D E φ)

/-- The correspondence retains the whole original index arrow and gives
every actual Hom of the original native marked groupoid. -/
def canonicalIndexedMarkedHomEquiv :=
  (Equiv.sigmaCongrRight (fun φ => matrixMarkEquiv J T D E φ)).trans
    (canonicalIndexedNativeHomEquiv J T D E)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
