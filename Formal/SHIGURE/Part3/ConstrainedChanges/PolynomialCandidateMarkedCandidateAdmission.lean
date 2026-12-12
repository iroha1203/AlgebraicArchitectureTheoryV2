import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExtractMarkedCandidate
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAtlasCriterion

/-! # Candidate evaluation preserves admission

## Implementation notes

For Theorem 8.6 retain the given inverse records on the original atlas.
The chart recovery of the evaluation supplies the required tests.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}

/-- Theorem 8.6 uses the local inverse entries required by Definition 8.5
to exhibit a valid cover of the same evaluated object. -/
theorem MarkedAffineCandidate.evaluate_admits (C : MarkedAffineCandidate P T)
    (decl : OriginalExtraCoordinates P T) (records : C.Records decl) :
    C.evaluate.val.admitsMarkedAtlas decl :=
  ⟨C.U, C.D.evaluateMarked_hasAtlas (T := T) (U := C.U)
    C.overlap C.arrays C.fixed C.common C.sections decl records⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
