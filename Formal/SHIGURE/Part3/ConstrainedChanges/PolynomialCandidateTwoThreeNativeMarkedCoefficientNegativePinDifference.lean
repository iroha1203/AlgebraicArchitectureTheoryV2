import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativePinReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegative

/-! # The actual D(3) named pin reads unequal fixed columns -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL IndependentMarkedDiagram
open PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals PolynomialCandidateIndexedExecution
open PolynomialCandidateNativePins ActualModelExamples

/-- At a common sort, extract column equality from heterogeneous point equality for the Definition
8.5 pin rejection argument. -/
private theorem column_eq_of_point_heq {S : Type*} {M : S → Type*} {s : S} {a b : M s}
    (h : HEq (⟨s, a⟩ : Sigma M) (⟨s, b⟩ : Sigma M)) : a = b :=
  eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h)).2

/-- Heterogeneous equality of the actual source and target named pins
would give equality of the two unequal fixed columns. -/
theorem selected_pin_not_heq : ¬ HEq selectedSourcePin selectedTargetPin := by
  intro same
  have columns := column_eq_of_point_heq
    (selectedSourcePin_readout.symm.trans (same.trans selectedTargetPin_readout))
  exact markedLocalization_rejects_changed_fixedValue ((cancel_epi selectedRank).1 columns)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative
