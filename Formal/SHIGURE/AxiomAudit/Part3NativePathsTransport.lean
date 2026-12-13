import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.ConstrainedChanges.FixedTransportCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeCompositeStateTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeModelStateTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeNaturalStateTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeNaturalWordTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordPathExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordPaths
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordWitnessTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeStateTransportExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.TransportTriangleDiagrams
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordTransportCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedPathTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedPathExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordTransportCompletionExamples

/-! # Original witnessed paths and arbitrary state transport kernel audit -/

namespace SHIGURE.AxiomAudit.Part3NativePathsTransport

/-- The original arbitrary lift admitted by the triangle fails operation preservation. -/
theorem arbitrary_lift_not_preserving :
    ¬ ∀ z : Bool,
      SHIGURE.ConstrainedChanges.NativeTransportExamples.lift
        (SHIGURE.ConstrainedChanges.NativeTransportExamples.target.obj.total ()
          (SHIGURE.Assignment.cons z SHIGURE.Assignment.empty)) =
      SHIGURE.ConstrainedChanges.NativeTransportExamples.source.obj.total ()
        (SHIGURE.Assignment.cons
          (SHIGURE.ConstrainedChanges.NativeTransportExamples.lift z) SHIGURE.Assignment.empty) :=
  SHIGURE.ConstrainedChanges.NativeTransportExamples.lift_not_preserving

#shigure_assert_standard_axioms_of [
  SHIGURE.ConstrainedChanges.FixedTransportCompletion.normalize_map,
  SHIGURE.ConstrainedChanges.FixedTransportCompletion.normalize_comparison,
  SHIGURE.ConstrainedChanges.FixedTransportCompletion.normalize_ofTransport,
  SHIGURE.ConstrainedChanges.FixedTransportCompletion.comparison_ext,
  SHIGURE.ConstrainedChanges.FixedTransportCompletion.comparisonOfNormalizeEq_eq,
  SHIGURE.ConstrainedChanges.FixedTransportCompletion.asStateTransport_inclusion,
  SHIGURE.ConstrainedChanges.NativeModelTransport.compositeModelMap_apply,
  SHIGURE.ConstrainedChanges.NativeModelTransport.compositeLift_comm,
  SHIGURE.ConstrainedChanges.NativeModelTransport.composite_word_dom,
  SHIGURE.ConstrainedChanges.NativeModelTransport.composite_word_observation,
  SHIGURE.ConstrainedChanges.NativeModelTransport.stateTransport_map,
  SHIGURE.ConstrainedChanges.NativeModelTransport.word_dom,
  SHIGURE.ConstrainedChanges.NativeModelTransport.word_evaluates,
  SHIGURE.ConstrainedChanges.NativeModelTransport.word_observation,
  SHIGURE.ConstrainedChanges.NativeModelTransport.word_dom_iff,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.naturalSteps,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.run_eq_eval,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.run_pullback_eq_translated,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.states_precompose,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.family_precompose,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.lift_naturality,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.original_word_dom_map,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.original_word_value_map,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.original_word_observation_map,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.overAlgebra_lift,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.overAlgebra_restriction,
  SHIGURE.ConstrainedChanges.NativeNaturalTransport.overAlgebra_declaration_exchange,
  SHIGURE.ConstrainedChanges.NativeRecordPathExamples.entry_preserves,
  SHIGURE.ConstrainedChanges.NativeRecordPathExamples.witness_no_comparison,
  SHIGURE.ConstrainedChanges.NativeRecordPathExamples.paths_distinct,
  SHIGURE.ConstrainedChanges.NativeRecordPathExamples.paths_no_comparison,
  SHIGURE.ConstrainedChanges.NativeRecordPathExamples.same_nerve,
  SHIGURE.ConstrainedChanges.NativeRecordPathExamples.same_evaluation,
  SHIGURE.ConstrainedChanges.NativeRecordPathExamples.twoRecords_evaluate,
  SHIGURE.ConstrainedChanges.NativeRecordPaths.toNerve_vertex,
  SHIGURE.ConstrainedChanges.NativeRecordPaths.toNerve_map_vertex,
  SHIGURE.ConstrainedChanges.NativeRecordPaths.toNerve_adjacent,
  SHIGURE.ConstrainedChanges.NativeRecordPaths.single_evaluate,
  SHIGURE.ConstrainedChanges.NativeRecordPaths.empty_evaluate,
  SHIGURE.ConstrainedChanges.NativeRecordPaths.pair_evaluate,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.rawMap_original,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.rawMap_fiber,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.rawMap_comparison,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.ruleMap_fiber,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.ruleMap_comparison,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.pathMap_vertex,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.pathMap_edge,
  SHIGURE.ConstrainedChanges.NativeRecordWitnessTransport.pathMap_evaluate,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.replacement_graph,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.projection_preserves,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.lift_comm,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.lift_not_preserving,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.lifted_word_dom,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.lifted_word,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.domainLift_not_reflecting,
  SHIGURE.ConstrainedChanges.NativeTransportExamples.domainLift_execution_fails,
  SHIGURE.ConstrainedChanges.TransportDiagrams.diagram_subobject_iff,
  SHIGURE.ConstrainedChanges.TransportDiagrams.diagram_transport_map,
  SHIGURE.ConstrainedChanges.TransportDiagrams.diagram_inclusion,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.originalMap_whole,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.normalize_ofLift,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.normalized_comm,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.normalized_word_dom,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.normalized_word_observation,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.comparison_recovery,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.ProjectionExample.primitive_tests,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.ProjectionExample.original_recovery,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.ProjectionExample.whole_lift_recovery,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.ProjectionExample.wrong_lift_rejected,
  SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion.ProjectionExample.accepted_lift_not_preserving,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.map_vertex,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.map_edge_witness,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.map_edge_whole,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.map_comparison_vertex,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.map_comparison_witness,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.map_evaluate,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.fixedMap_alpha,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.fixedMap_evaluate,
  SHIGURE.ConstrainedChanges.NativeDecoratedPaths.coefficientMap_edge_state,
  SHIGURE.ConstrainedChanges.NativeDecoratedPathExamples.mapped_original_witness,
  SHIGURE.ConstrainedChanges.NativeDecoratedPathExamples.mapped_original_state,
  SHIGURE.ConstrainedChanges.NativeDecoratedPathExamples.original_state_not_injective,
  SHIGURE.ConstrainedChanges.NativeDecoratedPathExamples.original_paths_no_comparison,
  SHIGURE.ConstrainedChanges.NativeDecoratedPathExamples.mapped_paths_no_comparison
]

end SHIGURE.AxiomAudit.Part3NativePathsTransport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3NativePathsTransport
