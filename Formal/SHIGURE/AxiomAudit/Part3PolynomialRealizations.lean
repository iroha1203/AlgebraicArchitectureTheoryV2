import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalStructures
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureCoefficientReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.DegenerateModelExamples

/-! # Kernel audit for natural polynomial primitive realizations -/

namespace SHIGURE.AxiomAudit.Part3PolynomialRealizations

/-- A nonempty audit namespace checked by the standard-axiom command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolynomialRealizations.InputCoordinate,
  SHIGURE.PolynomialRealizations.assignmentCoordinatesEquiv,
  SHIGURE.PolynomialRealizations.assignmentCoordinatesEquiv_apply,
  SHIGURE.PolynomialRealizations.NaturalStructure,
  SHIGURE.PolynomialRealizations.CoefficientStructure,
  SHIGURE.PolynomialRealizations.NaturalStructure.ext,
  SHIGURE.PolynomialRealizations.CoefficientStructure.ext,
  SHIGURE.PolynomialRealizations.CoefficientStructure.toNatural,
  SHIGURE.PolynomialRealizations.NaturalStructure.coefficients,
  SHIGURE.PolynomialRealizations.CoefficientStructure.coefficients_toNatural,
  SHIGURE.PolynomialRealizations.NaturalStructure.toNatural_coefficients,
  SHIGURE.PolynomialRealizations.structurePolynomialEquiv,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure_total,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure_quantity,
  SHIGURE.PolynomialRealizations.NaturalStructure.structureMap,
  SHIGURE.PolynomialRealizations.NaturalModel,
  SHIGURE.PolynomialRealizations.NaturalModel.evaluate,
  SHIGURE.PolynomialRealizations.NaturalModel.map,
  SHIGURE.PolynomialRealizations.NaturalModel.map_apply,
  SHIGURE.PolynomialRealizations.ActualModelExamples.SortName,
  SHIGURE.PolynomialRealizations.ActualModelExamples.Total,
  SHIGURE.PolynomialRealizations.ActualModelExamples.signature,
  SHIGURE.PolynomialRealizations.ActualModelExamples.natural,
  SHIGURE.PolynomialRealizations.ActualModelExamples.quantityTerm,
  SHIGURE.PolynomialRealizations.ActualModelExamples.zeroTerm,
  SHIGURE.PolynomialRealizations.ActualModelExamples.mixAtZero,
  SHIGURE.PolynomialRealizations.ActualModelExamples.theory,
  SHIGURE.PolynomialRealizations.ActualModelExamples.natural_laws,
  SHIGURE.PolynomialRealizations.ActualModelExamples.model,
  SHIGURE.PolynomialRealizations.ActualModelExamples.model_mix,
  SHIGURE.PolynomialRealizations.ActualModelExamples.model_observe,
  SHIGURE.PolynomialRealizations.ActualModelExamples.identityMap,
  SHIGURE.PolynomialRealizations.ActualModelExamples.doubling,
  SHIGURE.PolynomialRealizations.ActualModelExamples.doubling_apply,
  SHIGURE.PolynomialRealizations.ActualModelExamples.no_doubling_modelMap,
  SHIGURE.PolynomialRealizations.ActualModelExamples.reductionModTwo,
  SHIGURE.PolynomialRealizations.ActualModelExamples.reductionModTwo_three,
  SHIGURE.PolynomialRealizations.restrictNaturalMap,
  SHIGURE.PolynomialRealizations.restrictNaturalMap_evaluate,
  SHIGURE.PolynomialRealizations.extract_restrictNaturalMap,
  SHIGURE.PolynomialRealizations.CoefficientStructure.map,
  SHIGURE.PolynomialRealizations.CoefficientStructure.map_total,
  SHIGURE.PolynomialRealizations.CoefficientStructure.map_quantity,
  SHIGURE.PolynomialRealizations.CoefficientStructure.map_id,
  SHIGURE.PolynomialRealizations.CoefficientStructure.map_comp,
  SHIGURE.PolynomialRealizations.NaturalStructure.baseChange,
  SHIGURE.PolynomialRealizations.NaturalStructure.baseChange_total,
  SHIGURE.PolynomialRealizations.NaturalStructure.baseChange_quantity,
  SHIGURE.PolynomialRealizations.CoefficientStructure.toNatural_map,
  SHIGURE.PolynomialRealizations.NaturalStructure.coefficients_baseChange,
  SHIGURE.PolynomialRealizations.NaturalStructure.coefficients_injective,
  SHIGURE.PolynomialRealizations.NaturalStructure.baseChange_id,
  SHIGURE.PolynomialRealizations.NaturalStructure.baseChange_comp,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure_baseChange_total,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure_baseChange_quantity,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure_baseChange,
  SHIGURE.PolynomialRealizations.NaturalModel.baseChange,
  SHIGURE.PolynomialRealizations.NaturalModel.baseChange_val,
  SHIGURE.PolynomialRealizations.NaturalModel.baseChange_id,
  SHIGURE.PolynomialRealizations.NaturalModel.baseChange_comp,
  SHIGURE.PolynomialRealizations.NaturalStructure.eq_iff_coefficients_eq,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure_total_aeval,
  SHIGURE.PolynomialRealizations.NaturalStructure.toStructure_quantity_aeval,
  SHIGURE.PolynomialRealizations.NaturalStructure.eq_of_toStructure_eq,
  SHIGURE.PolynomialRealizations.NaturalStructure.eq_iff_toStructure_eq,
  SHIGURE.PolynomialRealizations.NaturalModel.evaluate_carrier,
  SHIGURE.PolynomialRealizations.NaturalModel.map_id,
  SHIGURE.PolynomialRealizations.NaturalModel.map_comp,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.zeroRankNatural,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.zeroRank_natural_eq,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.zeroRankSignature,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.zeroRankTheory,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.zeroRankModel,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.zeroRank_carrier_unique,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.zeroRank_carrier_nonempty,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.emptySortSignature,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.emptySortTheory,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.emptySortNatural,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.emptySortModel,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.emptySort_modelMaps_equal,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullarySignature,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullaryTheory,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullaryNatural,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_total_coefficient,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_quantity_coefficient,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_one_coefficient_ne_zero,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullaryModel,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_model_total,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_one_zeroRing_target,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_one_zeroRing_base,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_reductionToZeroRing,
  SHIGURE.PolynomialRealizations.DegenerateModelExamples.nullary_reductionToZeroRing_apply
]

end SHIGURE.AxiomAudit.Part3PolynomialRealizations

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3PolynomialRealizations
