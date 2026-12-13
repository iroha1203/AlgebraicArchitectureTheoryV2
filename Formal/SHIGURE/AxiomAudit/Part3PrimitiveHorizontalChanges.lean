import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalChanges
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveInterpretationTransport
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalTotal
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveRepresentativeTotal
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveRepresentativeTotalExamples

/-! # Kernel audit for raw primitive horizontal composition and representative transport -/

namespace SHIGURE.AxiomAudit.Part3PrimitiveHorizontalChanges

/-- A nonempty audit namespace checked by the standard-axiom command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SemanticChanges.primitiveHorizontalModelHom,
  SHIGURE.SemanticChanges.primitiveHorizontalModelHom_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal,
  SHIGURE.SemanticChanges.primitiveHorizontal_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal_toModelHom,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.sortInterpretation,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.boolModel,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.firstInterpretation,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.secondInterpretation,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.firstChange,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.secondChange,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.horizontal_uses_translated_sort,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.wrong_middle_component_fails,
  SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples.horizontal_not_injective,
  SHIGURE.SemanticChanges.PrimitiveModelMap.representativeModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.representativeModelHom_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_toModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_refl,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_trans,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_symm,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_symm',
  SHIGURE.SemanticChanges.PrimitiveModelMap.interpretationEquiv,
  SHIGURE.SemanticChanges.PrimitiveModelMap.interpretationEquiv_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.interpretationEquiv_toModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toTotalHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toTotalHom_theory,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toTotalHom_state,
  SHIGURE.SemanticChanges.PrimitiveModelMap.toTotalHom_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal_total_theory,
  SHIGURE.SemanticChanges.primitiveHorizontal_total_comp_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal_total_state,
  SHIGURE.SemanticChanges.primitiveHorizontal_toTotalHom,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.translation_nonidentity,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.source,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.middle,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.target,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.first,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.second,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.composite,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.composite_apply,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.model_readout,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.model_readout_composite,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.totalInput,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.total_clause,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.relation_clause,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.domain_clause,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.partial_value_clause,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.quantity_clause,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.composite_domain_not_reflected,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.composite_relation_not_reflected,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.fullFirst,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.changed_partial_composite_excluded,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.changed_quantity_composite_excluded,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.constantComposite,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.sourceComparison,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.targetComparison,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.comparison_readout,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.constant_composite_not_injective,
  SHIGURE.SemanticChanges.PrimitiveHorizontalExamples.identity_composite_square_fails,
  SHIGURE.SemanticChanges.primitiveHorizontal_transport_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal_transport,
  SHIGURE.SemanticChanges.primitiveIdentityModelHom,
  SHIGURE.SemanticChanges.primitiveIdentityModelHom_apply,
  SHIGURE.SemanticChanges.primitiveIdentity,
  SHIGURE.SemanticChanges.primitiveIdentity_apply,
  SHIGURE.SemanticChanges.primitiveIdentity_toModelHom,
  SHIGURE.SemanticChanges.primitiveHorizontal_comp_id_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal_comp_id,
  SHIGURE.SemanticChanges.primitiveHorizontal_id_comp_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal_id_comp,
  SHIGURE.SemanticChanges.primitiveHorizontal_assoc_apply,
  SHIGURE.SemanticChanges.primitiveHorizontal_assoc,
  SHIGURE.SemanticChanges.primitiveHorizontalComparison,
  SHIGURE.SemanticChanges.primitiveHorizontalComparison_sourceIso,
  SHIGURE.SemanticChanges.primitiveHorizontalComparison_targetIso,
  SHIGURE.SemanticChanges.primitiveHorizontalComparison_model_square,
  SHIGURE.SemanticChanges.primitiveComparison_square_trans,
  SHIGURE.SemanticChanges.primitiveHorizontalComparison_refl,
  SHIGURE.SemanticChanges.primitiveHorizontalComparison_trans,
  SHIGURE.SemanticChanges.primitiveTotal_inclusion_comp_apply,
  SHIGURE.SemanticChanges.primitiveTotal_comp_inclusion_apply,
  SHIGURE.SemanticChanges.primitiveComparison_total_square,
  SHIGURE.SemanticChanges.primitiveHorizontalComparison_total_square,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportModelHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportModelHom_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_toModelHom_quotient,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_toTotalHom_theory,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_toTotalHom,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_toTotalHom_apply,
  SHIGURE.SemanticChanges.PrimitiveModelMap.transportInterpretation_trans_toTotalHom,
  SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples.original,
  SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples.unitRepresentative,
  SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples.unitRepresentative_equivalent,
  SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples.unitRepresentative_operation_ne,
  SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples.changedRepresentative,
  SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples.changedRepresentative_toTotalHom,
  SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples.changedRepresentative_apply
]

end SHIGURE.AxiomAudit.Part3PrimitiveHorizontalChanges

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3PrimitiveHorizontalChanges
