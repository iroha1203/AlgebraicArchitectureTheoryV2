import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextEvaluatedValues

/-! # The original identity carries its evaluated and strict witnesses -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
  PolynomialIndexedCoefficients ActualModelExamples
  FinitePolynomialConditionalAffine FinitePolynomialConditionalAffine.FullOriginalExamples

/-- The accepted original identity yields an actual (8.1) witness, whose
two coordinate entries are carried by the actual proper restriction. -/
theorem properModFour_identity_has_matrix_evaluated_image :
    ∃ x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition,
      x.fst = properMatrixMarkedRecord false ∧
        ((properMatrixConditionalMap).obj x).fst =
          (properMatrixRestriction).obj (properMatrixMarkedRecord false) ∧
        ((properMatrixConditionalMap).obj x).snd = x.snd := by
  have accepted : ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord false)).as ∈
      properMatrixCondition := by
    change (fun _ : Fin 1 => ((properMatrixSourceEvaluation).obj
      (properMatrixMarkedRecord false)).as (0 : Fin 2)) ∈
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)
    rw [properMatrixForward_value]
    exact properModFourMark_identity_and_sign.1
  let x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition :=
    ⟨properMatrixMarkedRecord false, Discrete.mk ⟨_, accepted⟩, Iso.refl _⟩
  exact ⟨x, rfl, rfl, rfl⟩

/-- Both actual forward and inverse entries are retained by the strict display of the accepted record. -/
theorem properModFour_identity_strict_matrix_witness :
    ∃ x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition,
      x.fst = properMatrixMarkedRecord false ∧ (properMatrixStrictMap.obj x).snd = x.snd := by
  obtain ⟨x, hx, _, _⟩ := properModFour_identity_has_matrix_evaluated_image
  exact ⟨x, hx, rfl⟩


end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
