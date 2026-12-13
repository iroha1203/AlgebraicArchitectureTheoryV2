import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineExamplesChart

/-! # Native endpoint tests for the polynomial locus after Corollary 8.9

## Implementation notes

Construction 8.8 uses an actual identification of the endpoint. In the integral
quadratic example, the forward entry on the marked sort reads its sign. We also
keep the identity identification fixed and change only the unit polynomial.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint

open CategoryTheory MvPolynomial PolynomialRealizations FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation
  SemanticChanges.CompletionCandidates.GeneralQuadraticExamples

/-- API lemma for the polynomial locus after Corollary 8.9. The original
endpoint supplies the coefficient map and identification. The chart round
trip recovers the marked entry without a separate evaluation hypothesis. -/
theorem nativeCondition_iff_schemeReadout (y : OriginalEndpoint) :
    let x := absoluteEquiv.symm y
    letI : Algebra (BaseRing (R := ℤ) quadraticSpec) ℤ := x.1.toRingHom.toAlgebra
    NativeCondition quadraticSpec vertex endpointRank endpointModel
      parameterEvaluation chartEquation chartUnit
      (pointIso quadraticSpec vertex endpointRank endpointModel x.2) ↔
        ∃ p, schemeReadout p = y := by
  let x := absoluteEquiv.symm y
  letI : Algebra (BaseRing (R := ℤ) quadraticSpec) ℤ := x.1.toRingHom.toAlgebra
  change NativeCondition quadraticSpec vertex endpointRank endpointModel
    parameterEvaluation chartEquation chartUnit
    (pointIso quadraticSpec vertex endpointRank endpointModel x.2) ↔ _
  unfold NativeCondition
  rw [nativeEvaluation_formula]
  exact (chart_locus_iff (parameterValue x)).trans
    (schemeReadout_exists_iff_valueLocus y).symm

/-- Positive example for Corollary 8.9. The integral target supplies the
identity identification, whose marked entry is the unit one. -/
theorem nativeCondition_identity :
    let x := absoluteEquiv.symm targetEndpoint
    letI : Algebra (BaseRing (R := ℤ) quadraticSpec) ℤ := x.1.toRingHom.toAlgebra
    NativeCondition quadraticSpec vertex endpointRank endpointModel
      parameterEvaluation chartEquation chartUnit
      (pointIso quadraticSpec vertex endpointRank endpointModel x.2) :=
  (nativeCondition_iff_schemeReadout targetEndpoint).mpr
    original_endpoint_realized_in_conditional_chart

/-- Negative example for Corollary 8.9. The original sign identification
over the integers gives minus one and fails the same marked equation. -/
theorem not_nativeCondition_sign :
    let x := absoluteEquiv.symm sourceEndpoint
    letI : Algebra (BaseRing (R := ℤ) quadraticSpec) ℤ := x.1.toRingHom.toAlgebra
    ¬ NativeCondition quadraticSpec vertex endpointRank endpointModel
      parameterEvaluation chartEquation chartUnit
      (pointIso quadraticSpec vertex endpointRank endpointModel x.2) :=
  fun h => sign_identification_excluded_from_conditional_chart
    ((nativeCondition_iff_schemeReadout sourceEndpoint).mp h)

/-- Unit test for Corollary 8.9. On the same integral identity as in
`nativeCondition_identity`, the marked equation forces the proposed new
unit X − 1 to vanish. The integers supply nontriviality. -/
theorem not_nativeCondition_identity_changed_unit :
    let x := absoluteEquiv.symm targetEndpoint
    letI : Algebra (BaseRing (R := ℤ) quadraticSpec) ℤ := x.1.toRingHom.toAlgebra
    ¬ NativeCondition quadraticSpec vertex endpointRank endpointModel
      parameterEvaluation chartEquation chartEquation
      (pointIso quadraticSpec vertex endpointRank endpointModel x.2) := by
  intro x h
  have hu := h.2 0
  rw [h.1 0] at hu
  exact not_isUnit_zero hu

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint
