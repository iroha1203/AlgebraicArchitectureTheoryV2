import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidateEquivalence

/-! # Evaluation of the recorded matrix groupoid on the admitted locus

## Implementation notes

Theorem 8.6 first evaluates all literal matrix arrows on the chart
objects, then uses marked descent to reach independently specified
objects. This is the equivalence over a fixed base, before change of
coefficients or restriction of the supporting context.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

/-- The independent objects of Definition 8.5 before the extra locus. -/
private abbrev native (i : I) (A : {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations}) := A

local notation "G" => independentMarkedGroupoid J (native (P := P) (T := T))

/-- At the original base of Theorem 8.6 the compatible arrays with
inverse records and all matrix arrows evaluate equivalently onto the
independent marked objects satisfying the atlas test of Definition 8.5. -/
def recordedMatrixLocusEquivalence :
    letI := G
    letI := recordedMatrixGroupoid J decl
    (Σ i, RecordedCandidate decl i) ≌ (markedAtlasLocus J decl).FullSubcategory := by
  letI := G
  exact @CategoryTheory.Equivalence.trans _ (recordedMatrixGroupoid J decl).toCategory
    _ (independentMarkedGroupoid J (readRecordedCandidate decl)).toCategory _ _
    (recordedMatrixEquivalence J decl) (recordedCandidateEquivalence J decl)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
