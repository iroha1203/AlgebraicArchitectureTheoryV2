import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # The actual quadratic fixed pin on D(2) and D(3) -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open RawPairwiseGL

private abbrev fixedBlock : quadraticSpec.FixedBlock := ()
private abbrev two : localCover.I₀ := (0 : Fin 2)
private abbrev three : localCover.I₀ := (1 : Fin 2)

/-- The original nonempty fixed signature of the quadratic chart has its own
full fixed pin, recovered on both actual affine members of the cover. -/
theorem originalFixedPin_recovers_two_three (s : (quadraticSpec.fixedSignature fixedBlock).SortType) :
    (originalPairwise.originalChartPin two (quadraticSpec.fixedVertex fixedBlock)
      ((quadraticSpec.fixedNames fixedBlock).val.onSort s)
      (originalPairwise.originalFixedComparisonPin fixedBlock s) =
        originalPairwise.originalLocalFixedComparisonPin fixedBlock s two) ∧
    (originalPairwise.originalChartPin three (quadraticSpec.fixedVertex fixedBlock)
      ((quadraticSpec.fixedNames fixedBlock).val.onSort s)
      (originalPairwise.originalFixedComparisonPin fixedBlock s) =
        originalPairwise.originalLocalFixedComparisonPin fixedBlock s three) :=
  ⟨originalPairwise.originalChartPin_fixed fixedBlock s two,
    originalPairwise.originalChartPin_fixed fixedBlock s three⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
