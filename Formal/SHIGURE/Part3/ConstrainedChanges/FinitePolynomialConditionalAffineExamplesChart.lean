import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineMarkedScheme

/-! # The original identity and sign identification on one conditional scheme -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples

open CategoryTheory MarkedEndpoint

/-- The original target and its identity identification have a point of
the affine conditional chart over ℤ. Readout recovers the entire pair. -/
theorem original_endpoint_realized_in_conditional_chart :
    ∃ p, schemeReadout p = targetEndpoint := by
  apply (schemeReadout_exists_iff_valueLocus _).mpr
  rw [chart_value_of_original]
  simpa only [targetEndpoint, endpointAtIdentity_apply] using marked_target_value_locus

/-- For the same chart and marked coordinate, no point reads out the
original source with the actual external sign identification. -/
theorem sign_identification_excluded_from_conditional_chart :
    ¬ ∃ p, schemeReadout p = sourceEndpoint := by
  intro h
  have goodValue := (schemeReadout_exists_iff_valueLocus _).mp h
  rw [chart_value_of_original] at goodValue
  apply marked_source_outside_finite_locus
  rw [sign_value]
  simpa only [sourceEndpoint, endpointAtSign_apply, parameterScalar] using goodValue

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples
