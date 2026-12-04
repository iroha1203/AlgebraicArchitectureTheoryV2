import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMapExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveCarrierExamples

/-! # Kernel audit for the primitive-model comparison of Chapter 7.3 -/

namespace SHIGURE.AxiomAudit.Part3PrimitiveModelMaps

/-- A nonempty audit namespace checked by the standard-axiom command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SemanticChanges.CarrierMaps,
  SHIGURE.SemanticChanges.PrimitivePreserves,
  SHIGURE.SemanticChanges.PrimitivePreserves.toStructureMap,
  SHIGURE.SemanticChanges.PrimitivePreserves.toModelHom,
  SHIGURE.SemanticChanges.PrimitivePreserves.toModelHom_apply,
  SHIGURE.SemanticChanges.PrimitivePreserves.evaluates_map,
  SHIGURE.SemanticChanges.PrimitivePreserves.holds_map,
  SHIGURE.SemanticChanges.PrimitiveModelMap,
  SHIGURE.SemanticChanges.PrimitiveModelMap.onSort,
  SHIGURE.SemanticChanges.PrimitiveModelMap.preserves,
  SHIGURE.SemanticChanges.PrimitiveModelMap.ext,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toModelHom_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.ofModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.ofModelHom_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toModelHom_ofModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.ofModelHom_toModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.modelHomEquiv,
  SHIGURE.SemanticChanges.PrimitiveModelMap.modelHomEquiv_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toModelHom_surjective,
  SHIGURE.SemanticChanges.PrimitiveModelMap.preserves_iff_exists_modelHom,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.signature,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.theory,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.translation,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.interpretation,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.realization,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.model,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.operation_evaluates_iff,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.relation_holds_iff,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.domain_holds_iff,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.restricted_to_full_preserves,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.restrictedToFull,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.restrictedToFull_apply,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.input,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.domain_not_reflected,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.relation_not_reflected,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.full_to_restricted_domain_fails,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.full_to_restricted_relation_fails,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.constant_preserves,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.recovered_constant_not_injective,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.changedTotal,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.changed_total_fails,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.changedPartial,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.changed_partial_value_fails,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.changedQuantity,
  SHIGURE.SemanticChanges.PrimitiveComparisonExamples.changed_quantity_fails,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.signature,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.theory,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.interpretation,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.source,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.target,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.any_function_preserves,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.emptyArrow,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.empty_source,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.independent_target_sorts,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.no_raw_map_to_empty,
  SHIGURE.SemanticChanges.PrimitiveCarrierExamples.no_model_arrow_to_empty
]

end SHIGURE.AxiomAudit.Part3PrimitiveModelMaps

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3PrimitiveModelMaps
