import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativePinCriterion
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativePinDifference

/-! # Failure of named-pin preservation by the D(3) pullback -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open LocalizedFixedPinNegative

/-- The actual D(3) pullback of the bare whole original comparison fails the
named-pins predicate at the original positive fixed name after its value is replaced. -/
theorem localizedWhole_rejects_changed_namedFixedPin :
    type_of% (localized_rejection_of_pin_difference selected selected_pin_not_heq) :=
  localized_rejection_of_pin_difference selected selected_pin_not_heq

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
