import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextEvaluatedValues

/-! # The original sign has no evaluated witness before or after restriction -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
  PolynomialIndexedCoefficients ActualModelExamples
  FinitePolynomialConditionalAffine FinitePolynomialConditionalAffine.FullOriginalExamples

/-- The rejected original sign has no actual (8.1) witness over the
same two-coordinate condition before or after the proper restriction. -/
theorem properModFour_sign_has_no_matrix_evaluated_lift :
    (¬ ∃ x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition,
      x.fst = properMatrixMarkedRecord true) ∧
    ¬ ∃ y : EvaluatedFiber properMatrixTargetEvaluation properMatrixCondition,
      y.fst = (properMatrixRestriction).obj (properMatrixMarkedRecord true) := by
  have rejected : ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord true)).as ∉
      properMatrixCondition := by
    change (fun _ : Fin 1 => ((properMatrixSourceEvaluation).obj
      (properMatrixMarkedRecord true)).as (0 : Fin 2)) ∉
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)
    rw [properMatrixForward_value]
    exact properModFourMark_identity_and_sign.2
  constructor
  · rintro ⟨x, hx⟩
    exact rejected (by
      rw [← hx, Discrete.eq_of_hom x.iso.hom]
      exact x.snd.as.property)
  · rintro ⟨y, hy⟩
    exact rejected (by
      rw [← properMatrixRestriction_value true, ← hy, Discrete.eq_of_hom y.iso.hom]
      exact y.snd.as.property)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
