import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativeData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution

/-! # Selecting the positive fixed name in the actual D(3) named family -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL IndependentMarkedDiagram
open PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals PolynomialCandidateIndexedExecution
open PolynomialCandidateNativePins ActualModelExamples

/-- The prescribed named family of the actual pulled independent data. -/
abbrev chartPins := independentNamedPins index chartRead

/-- Choose the positive block's unique sort to detect a change of value at a fixed name in
Definition 8.5. -/
private abbrev fixedName : FixedNames markedSpec markedSpec.shape rfl () := ⟨⟨.positive, rfl⟩, ()⟩

/-- Select the original positive fixed name with its prescribed rank one. -/
def selected : (chartPins.names 1 ()).obj star :=
  Sum.inr (Sum.inr (Sum.inl ⟨fixedName, rfl⟩))

/-- The positive fixed pin read from the source of the actual comparison. -/
abbrev selectedSourcePin := chartPins.pin source 1 () selected

/-- The positive fixed pin read from the target of the actual comparison. -/
abbrev selectedTargetPin := chartPins.pin target 1 () selected

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative
