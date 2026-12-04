import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalTransformations
import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMaps
import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalLinearMatrices
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMapExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalModelExamples

/-! # Kernel audit for the generic-input correspondences of Lemma 8.4 -/

namespace SHIGURE.AxiomAudit.Part3NaturalPolynomialMaps

/-- A nonempty namespace for the kernel audit of the generic-input correspondences. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.coordinateFunctor,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.toNatTrans,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ofNatTrans,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.naturalTransformationEquiv,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.polynomialNaturalTransformationEquiv,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.NaturalMap,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.evaluate,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.extract,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.evaluate_extract_apply,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.extract_evaluate,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.evaluate_extract,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.polynomialEquiv,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.evaluate_injective,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.NaturalLinearMap,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.NaturalLinearMap.toNaturalMap,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.NaturalLinearMap.ext,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.evaluateMatrix,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.extractMatrix,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.matrix_basis,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.evaluateMatrix_extract_app,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.extractMatrix_evaluateMatrix,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.matrixEquiv,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.extract_toNaturalMap,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.square,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.square_apply,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.extract_square,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.evaluate_square,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.square_polynomial_unique,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.square_int_not_additive,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.square_not_naturalLinearMap,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.identity,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.extractMatrix_identity,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.evaluateMatrix_identity,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.empty_input_polynomial,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.empty_output_polynomial,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.empty_input_matrix_apply,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.empty_output_matrix,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.zero_ring_polynomial,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples.zero_ring_matrix,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.signature,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.theory,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.realization,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.model,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.realization_total,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.realization_total_eq_aeval,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.squareTerm,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.squareTerm_evaluates,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.structureMap,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.modelMap,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.modelMap_apply,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.modelMap_id,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.modelMap_comp,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.reductionModTwo,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.reductionModTwo_total,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.reductionModTwo_three,
  SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples.reductionModTwo_not_injective
]

end SHIGURE.AxiomAudit.Part3NaturalPolynomialMaps

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3NaturalPolynomialMaps
