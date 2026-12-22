import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeAdmissibleInputs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeAuxiliaryAction
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeGeneratorGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeInputTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeLocalTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMovingSolutions
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMovingTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeNamedOutputExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativePrimitiveFamilies
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeProblemCoefficients
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeProblemSolutions
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeProblemTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecordAssembly
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecordCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRowExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxPresentations
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxWords
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypeExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypeGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypeTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypedSolutions
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeWordExamples

/-! # Kernel audit for typed transports and their actual action on solutions (§22.3) -/

namespace SHIGURE.AxiomAudit.Part7TypedRules

open Reconstruction.Relative

/-- The auxiliary bit distinguishes two transports with identical output graphs. -/
theorem check_exchange_entries :
    ¬ ((AuxiliaryAction.table 1).1.1 AuxiliaryAction.point AuxiliaryAction.point
      AuxiliaryAction.exchange).val.2.graph true false true ∧
    ((AuxiliaryAction.table AuxiliaryAction.standard).1.1 AuxiliaryAction.point
      AuxiliaryAction.point AuxiliaryAction.exchange).val.2.graph true false true :=
  AuxiliaryAction.exchange_entries.2.2

/-- Distinct parameter names remain distinct on the actual local tables. -/
theorem check_parameter_names :
    NamedOutputExamples.candidate false ≠ NamedOutputExamples.candidate true ∧
      NamedOutputExamples.record false ≠ NamedOutputExamples.record true :=
  ⟨NamedOutputExamples.candidate_ne, NamedOutputExamples.record_ne⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Reconstruction.Relative.RuleFamily.presentation,
  SHIGURE.Reconstruction.Relative.RuleFamily.solutions,
  SHIGURE.Reconstruction.Relative.RuleFamily.data,
  SHIGURE.Reconstruction.Relative.RuleFamily.transported,
  SHIGURE.Reconstruction.Relative.RuleFamily.comparison,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.Base,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.point,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.exchange,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.Action,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.standard,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.shape,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.carrier,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.rules,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.graph,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.presentation,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.allowed,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.records,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.primitive,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.transport,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.edge,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.comparisons,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.admissibility,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.meanings,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.extension,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.table,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.movement_table,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.output_graph,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.auxiliary_graphs,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.exchange_entries,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.distinct_extensions,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.leaf,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.eval_leaf,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.transported_leaf,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.exchange_candidates,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.sound,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.output,
  SHIGURE.Reconstruction.Relative.AuxiliaryAction.evaluation_output,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.edges,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.edge_entry,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.actions,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.generators,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.rows,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.raw_entry,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.generator_entry,
  SHIGURE.Reconstruction.Relative.Problem.final_entries,
  SHIGURE.Reconstruction.Relative.Problem.final_candidate,
  SHIGURE.Reconstruction.Relative.Problem.local_entries,
  SHIGURE.Reconstruction.Relative.Problem.record_inverse,
  SHIGURE.Reconstruction.Relative.Problem.actual_transport,
  SHIGURE.Reconstruction.Relative.Problem.actual_comparison,
  SHIGURE.Reconstruction.Relative.Problem.actual_candidate,
  SHIGURE.Reconstruction.Relative.Problem.actual_push,
  SHIGURE.Reconstruction.Relative.Problem.localAction,
  SHIGURE.Reconstruction.Relative.Problem.local_admission,
  SHIGURE.Reconstruction.Relative.Problem.moving_push,
  SHIGURE.Reconstruction.Relative.Problem.moving_candidate,
  SHIGURE.Reconstruction.Relative.Problem.responses,
  SHIGURE.Reconstruction.Relative.Problem.moving,
  SHIGURE.Reconstruction.Relative.Problem.ambient,
  SHIGURE.Reconstruction.Relative.Problem.semantic,
  SHIGURE.Reconstruction.Relative.Problem.symbols,
  SHIGURE.Reconstruction.Relative.Problem.primitive,
  SHIGURE.Reconstruction.Relative.Problem.output_entry,
  SHIGURE.Reconstruction.Relative.Problem.parameter_entry,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.point,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.rules,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.allowed,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.transport,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.fields,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.presentation,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.admitted,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.record,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.candidate,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.candidate_eval,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.record_ne,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.candidate_ne,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.comparison,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.transport_id,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.transported_names,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.inverse_names,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.evaluation,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.solution,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.representatives_identify,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.solution_names,
  SHIGURE.Reconstruction.Relative.NamedOutputExamples.solution_comparison,
  SHIGURE.Reconstruction.Relative.RuleFamily.fromFields,
  SHIGURE.Reconstruction.Relative.RuleFamily.fieldSolutions,
  SHIGURE.Reconstruction.Relative.RuleFamily.transported_fields,
  SHIGURE.Reconstruction.Relative.RuleFamily.comparison_fields,
  SHIGURE.Reconstruction.Relative.RuleFamily.comparison_over,
  SHIGURE.Reconstruction.Relative.Problem.withCoefficients,
  SHIGURE.Reconstruction.Relative.Problem.mark_entry,
  SHIGURE.Reconstruction.Relative.Problem.marked_value,
  SHIGURE.Reconstruction.Relative.Problem.presentation,
  SHIGURE.Reconstruction.Relative.Problem.solutions,
  SHIGURE.Reconstruction.Relative.Problem.transported,
  SHIGURE.Reconstruction.Relative.Problem.predicates,
  SHIGURE.Reconstruction.Relative.Problem.Specification,
  SHIGURE.Reconstruction.Relative.Problem.tables,
  SHIGURE.Reconstruction.Relative.Problem.predicate_entry,
  SHIGURE.Reconstruction.Relative.Problem.transport_entry,
  SHIGURE.Reconstruction.Relative.Problem.action,
  SHIGURE.Reconstruction.Relative.Problem.endpoint,
  SHIGURE.Reconstruction.Relative.Problem.realization,
  SHIGURE.Reconstruction.Relative.Problem.records,
  SHIGURE.Reconstruction.Relative.Problem.values,
  SHIGURE.Reconstruction.Relative.Problem.evaluation,
  SHIGURE.Reconstruction.Relative.Problem.endpoint_pair,
  SHIGURE.Reconstruction.Relative.Problem.realization_pair,
  SHIGURE.Reconstruction.Relative.Labels.decode,
  SHIGURE.Reconstruction.Relative.Labels.restrict_decode,
  SHIGURE.Reconstruction.Relative.Labels.decode_restrict,
  SHIGURE.Reconstruction.Relative.Labels.reverse,
  SHIGURE.Reconstruction.Relative.Labels.reverse_restrict,
  SHIGURE.Reconstruction.Relative.Labels.restrict_reverse,
  SHIGURE.Reconstruction.Relative.Labels.records,
  SHIGURE.Reconstruction.Relative.RuleFields.exactRecords,
  SHIGURE.Reconstruction.Relative.RuleFields.exactRecords_inverse_obj,
  SHIGURE.Reconstruction.Relative.RuleFields.exactRecords_inverse_map,
  SHIGURE.Reconstruction.Relative.RuleFamily.record_unit,
  SHIGURE.Reconstruction.Relative.RuleFamily.record_counit,
  SHIGURE.Reconstruction.Relative.RuleFamily.recordReading_naturality,
  SHIGURE.Reconstruction.Relative.RuleFamily.recordAssembly_naturality,
  SHIGURE.Reconstruction.Relative.RuleFamily.record_mapId,
  SHIGURE.Reconstruction.Relative.RuleFamily.record_mapComp,
  SHIGURE.Reconstruction.Relative.FamilyExamples.row_check,
  SHIGURE.Reconstruction.Relative.Row.ofIso,
  SHIGURE.Reconstruction.Relative.Row.ofIso_recovery,
  SHIGURE.Reconstruction.Relative.Row.ofEquivalence,
  SHIGURE.Reconstruction.Relative.Row.rules,
  SHIGURE.Reconstruction.Relative.Row.rules_data,
  SHIGURE.Reconstruction.Relative.Row.rules_map,
  SHIGURE.Reconstruction.Relative.Row.rules_inverse,
  SHIGURE.Reconstruction.Relative.Row.rules_read_assemble,
  SHIGURE.Reconstruction.Relative.Row.rules_assemble_read,
  SHIGURE.Reconstruction.Relative.Row.presentation,
  SHIGURE.Reconstruction.Relative.Row.reconstruct,
  SHIGURE.Reconstruction.Relative.Row.reconstruct_base,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.corner,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.word,
  SHIGURE.Reconstruction.Relative.GeneratorGraphs.word_iff,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.rows,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.assemble_read,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.read_assemble,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.edge_entry,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.meaning_entry,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.meaning_table_iff,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.freeEvaluation_generator,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.relation_entry,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.relation_table_iff,
  SHIGURE.Reconstruction.Relative.SyntaxPresentations.relationsSound_iff,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.Extension,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.rows,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.withPresentations,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.movement,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.words,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.meanings,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.admissible,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.output_iff,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.parameter_iff,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.preserves,
  SHIGURE.Reconstruction.Relative.SyntaxTransport.evaluation,
  SHIGURE.Reconstruction.Relative.SyntaxWords.rows,
  SHIGURE.Reconstruction.Relative.SyntaxWords.unit_entry,
  SHIGURE.Reconstruction.Relative.SyntaxWords.comp_entry,
  SHIGURE.Reconstruction.Relative.SyntaxWords.read_unit_entry,
  SHIGURE.Reconstruction.Relative.SyntaxWords.read_comp_entry,
  SHIGURE.Reconstruction.Relative.SyntaxWords.interchange_relation,
  SHIGURE.Reconstruction.Relative.TypeExamples.shape,
  SHIGURE.Reconstruction.Relative.TypeExamples.rules,
  SHIGURE.Reconstruction.Relative.TypeExamples.actions,
  SHIGURE.Reconstruction.Relative.TypeExamples.valid_iff,
  SHIGURE.Reconstruction.Relative.TypeExamples.simultaneous_valid,
  SHIGURE.Reconstruction.Relative.TypeExamples.single_flip_not_valid,
  SHIGURE.Reconstruction.Relative.TypeExamples.restricted_domain_test,
  SHIGURE.Reconstruction.Relative.TypeExamples.valid_without_domain_reflection,
  SHIGURE.Reconstruction.Relative.TypeExamples.tables,
  SHIGURE.Reconstruction.Relative.TypeExamples.assemble_tables,
  SHIGURE.Reconstruction.Relative.TypeExamples.graph_answers,
  SHIGURE.Reconstruction.Relative.TypeExamples.same_output_different_tables,
  SHIGURE.Reconstruction.Relative.TypeExamples.leaf,
  SHIGURE.Reconstruction.Relative.TypeExamples.eval_transported_leaf,
  SHIGURE.Reconstruction.Relative.TypeExamples.transported_leaf_ne,
  SHIGURE.Reconstruction.Relative.TypeExamples.preserves_all,
  SHIGURE.Reconstruction.Relative.TypeExamples.allowed,
  SHIGURE.Reconstruction.Relative.TypeExamples.auxiliary_admissibility_test,
  SHIGURE.Reconstruction.Relative.TypeGraphs.Actions,
  SHIGURE.Reconstruction.Relative.TypeGraphs.maps,
  SHIGURE.Reconstruction.Relative.TypeGraphs.rows,
  SHIGURE.Reconstruction.Relative.TypeGraphs.data_entry,
  SHIGURE.Reconstruction.Relative.TypeGraphs.parameter_entry,
  SHIGURE.Reconstruction.Relative.TypeGraphs.preserves_iff,
  SHIGURE.Reconstruction.Relative.TypeGraphs.chain,
  SHIGURE.Reconstruction.Relative.TypeGraphs.localize,
  SHIGURE.Reconstruction.Relative.TypeGraphs.localize_data,
  SHIGURE.Reconstruction.Relative.TypeGraphs.localize_parameter,
  SHIGURE.Reconstruction.Relative.TypeGraphs.localize_preserves,
  SHIGURE.Reconstruction.Relative.TypeGraphs.expression,
  SHIGURE.Reconstruction.Relative.TypeGraphs.candidate,
  SHIGURE.Reconstruction.Relative.TypeGraphs.candidate_inverse,
  SHIGURE.Reconstruction.Relative.Problem.reading_push,
  SHIGURE.Reconstruction.Relative.Problem.final_reading,
  SHIGURE.Reconstruction.Relative.Problem.moving_solutions,
  SHIGURE.Reconstruction.Relative.WordExamples.all_allowed,
  SHIGURE.Reconstruction.Relative.WordExamples.meanings_check,
  SHIGURE.Reconstruction.Relative.WordExamples.selected_words
]

end SHIGURE.AxiomAudit.Part7TypedRules

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7TypedRules
