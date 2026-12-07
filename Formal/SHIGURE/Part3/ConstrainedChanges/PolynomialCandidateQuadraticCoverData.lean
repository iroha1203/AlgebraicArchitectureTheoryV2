import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverComparison

/-! # The quadratic pairwise GL on the actual D(2), D(3) cover -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-- The original chart points and their identity GL form the actual raw datum
on the existing D(2), D(3) cover. -/
def originalPairwise : RawPairwiseGL quadraticSpec integralTest localCover :=
  RawPairwiseGL.ofIdentityComparisons quadraticSpec integralTest localCover originalCoverPoint
    originalOverlapComparison originalOverlapComparison_matrices

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
