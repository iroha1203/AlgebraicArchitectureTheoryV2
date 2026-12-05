import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonData
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedDistinctMapExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEmptyReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedReadback
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedTargetReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelReadback
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelRoundtrip
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNonliteralReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedObjectEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedObjectEquivalenceExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedReadAssembly
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructureExtensionality

/-! # Kernel audit for all actual mixed-model readback and whole object equivalence -/

namespace SHIGURE.AxiomAudit.Part3LiteralMixedRoundtrips

/-- A nonempty namespace checked by the standard dependency command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonData,
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonData.source,
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonData.target,
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonData.maps,
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonData.preserves,
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonData.ext,
  SHIGURE.SemanticChanges.LiteralMixed.assembleData,
  SHIGURE.SemanticChanges.LiteralMixed.assembleData_obj,
  SHIGURE.SemanticChanges.LiteralMixed.assembleData_source,
  SHIGURE.SemanticChanges.LiteralMixed.assembleData_target,
  SHIGURE.SemanticChanges.LiteralMixed.assembleData_maps,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.fixedModel,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.source_model,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.target_model,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.readout,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.rawHconstFalse,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.rawHconstTrue,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.read_false,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.read_true,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.raw_maps_ne,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.read_maps_ne,
  SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples.fixed_models_ne,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.boolFixedModel,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.bool_source_model,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.bool_target_model,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.bool_readout,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.emptyCarrierFixedModel,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.emptyCarrier_source_model,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.emptyCarrier_target_model,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.emptyCarrier_readout,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.noSortFixedModel,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.noSort_source_model,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.noSort_target_model,
  SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples.noSort_readout,
  SHIGURE.SemanticChanges.LiteralMixed.relation_eq_of_fixed,
  SHIGURE.SemanticChanges.LiteralMixed.domain_eq_of_fixed,
  SHIGURE.SemanticChanges.LiteralMixed.graph_eq_of_fixed,
  SHIGURE.SemanticChanges.LiteralMixed.readSource_assemble,
  SHIGURE.SemanticChanges.LiteralMixed.readTarget_assemble,
  SHIGURE.SemanticChanges.LiteralMixed.readVariableMaps_assemble_heq,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.fixedModel,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.fixedModel_obj,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.source_fixed_model,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.target_fixed_model,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.raw_maps_readback,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.projection_readout,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.projection_not_injective,
  SHIGURE.SemanticChanges.LiteralMixedFixedTargetReadbackExamples.whole_roundtrip,
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonFixedModel,
  SHIGURE.SemanticChanges.LiteralMixed.readSource,
  SHIGURE.SemanticChanges.LiteralMixed.readTarget,
  SHIGURE.SemanticChanges.LiteralMixed.readSource_model,
  SHIGURE.SemanticChanges.LiteralMixed.readTarget_model,
  SHIGURE.SemanticChanges.LiteralMixed.readSource_carrier,
  SHIGURE.SemanticChanges.LiteralMixed.readTarget_carrier,
  SHIGURE.SemanticChanges.LiteralMixed.readVariableMaps,
  SHIGURE.SemanticChanges.LiteralMixed.readVariableMaps_apply,
  SHIGURE.SemanticChanges.LiteralMixed.readVariableMaps_assemble,
  SHIGURE.SemanticChanges.LiteralMixed.ComparisonFixedModel.ext,
  SHIGURE.SemanticChanges.LiteralMixed.readAssembly_eq,
  SHIGURE.SemanticChanges.LiteralMixed.readPreserves,
  SHIGURE.SemanticChanges.LiteralMixed.reassemble,
  SHIGURE.SemanticChanges.LiteralMixed.reassemble_obj,
  SHIGURE.SemanticChanges.LiteralMixed.reassemble_model,
  SHIGURE.SemanticChanges.LiteralMixed.reassemble_eq,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.written_laws,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.written_preserves,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.canonical_preserves,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.fixedModel,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.fixedModel_obj,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.compatible_representative_laws,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.read_source,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.read_target,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.read_maps,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.reassemble_fixedModel,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.fixed_replacement_not_literal,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.original_source_not_canonical,
  SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples.original_source_not_model,
  SHIGURE.SemanticChanges.LiteralMixed.readData,
  SHIGURE.SemanticChanges.LiteralMixed.readData_source,
  SHIGURE.SemanticChanges.LiteralMixed.readData_target,
  SHIGURE.SemanticChanges.LiteralMixed.readData_maps,
  SHIGURE.SemanticChanges.LiteralMixed.assembleData_readData,
  SHIGURE.SemanticChanges.LiteralMixed.readData_assembleData,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonDataEquiv,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonDataEquiv_apply,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonDataEquiv_symm_apply,
  SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples.originalData,
  SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples.originalData_roundtrip,
  SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples.actualModel_roundtrip,
  SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples.equivalence_source,
  SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples.equivalence_target,
  SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples.equivalence_maps,
  SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples.distinct_maps_remain_distinct,
  SHIGURE.SemanticChanges.LiteralMixed.readAssembly,
  SHIGURE.SemanticChanges.LiteralMixed.readAssembly_carrier,
  SHIGURE.SemanticChanges.LiteralMixed.readAssembly_left,
  SHIGURE.SemanticChanges.LiteralMixed.readAssembly_right,
  SHIGURE.SemanticChanges.LiteralMixed.readAssembly_maps,
  SHIGURE.SemanticChanges.LiteralMixedReadbackExamples.source_model,
  SHIGURE.SemanticChanges.LiteralMixedReadbackExamples.target_model,
  SHIGURE.SemanticChanges.LiteralMixedReadbackExamples.projection_readout,
  SHIGURE.SemanticChanges.LiteralMixedReadbackExamples.projection_not_injective,
  SHIGURE.SemanticChanges.LiteralMixedReadbackExamples.no_empty_domain_model,
  SHIGURE.SemanticChanges.LiteralMixed.eq_of_endpoint_reducts_and_maps
]

end SHIGURE.AxiomAudit.Part3LiteralMixedRoundtrips

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3LiteralMixedRoundtrips
