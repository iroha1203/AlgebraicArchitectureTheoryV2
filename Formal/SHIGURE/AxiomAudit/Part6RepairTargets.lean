import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Actual
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Endpoint
import Formal.SHIGURE.Part6.RepairObservation.Conservation.EndpointCost
import Formal.SHIGURE.Part6.RepairObservation.Conservation.MappingCone
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Procedures
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Specified
import Formal.SHIGURE.Part6.RepairObservation.Conservation.StrictExample
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Target
import Formal.SHIGURE.Part6.RepairObservation.Conservation.TargetPair
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Transfer
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Transport
import Formal.SHIGURE.Part6.RepairObservation.Conservation.TwoConditions
import Formal.SHIGURE.Part6.RepairObservation.Linear.Transfer

/-! # Kernel audit for transport of actual repairs with a specified target -/

namespace SHIGURE.AxiomAudit.Part6RepairTargets

open Ariadne.Conservation.Target.Example

/-- Section 21.9. An actual lift need not hit the prescribed number strictly. -/
theorem check_strict :
    Ariadne.Recovery.Cone.obstruction comparison origin.closed target = 0 ∧
      Ariadne.Conservation.Target.strictClass comparison origin.closed target ≠ 0 :=
  contrast

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Conservation.Target.actual_coordinates,
  SHIGURE.Ariadne.Conservation.Target.actual_equality,
  SHIGURE.Ariadne.Conservation.Target.actual_strict,
  SHIGURE.Ariadne.Conservation.Target.actual_transport,
  SHIGURE.Ariadne.Conservation.Target.bijective_of_value,
  SHIGURE.Ariadne.Conservation.Target.target_bijective,
  SHIGURE.Ariadne.Conservation.Target.actual_cost,
  SHIGURE.Ariadne.Conservation.Target.coordinates,
  SHIGURE.Ariadne.Conservation.Target.coordinates_apply,
  SHIGURE.Ariadne.Conservation.Target.arrows,
  SHIGURE.Ariadne.Conservation.Target.arrows_apply,
  SHIGURE.Ariadne.Conservation.Target.numerical_iff,
  SHIGURE.Ariadne.Conservation.Target.strictOutput,
  SHIGURE.Ariadne.Conservation.Target.strictOutput_apply,
  SHIGURE.Ariadne.Conservation.Target.exact_lifts,
  SHIGURE.Ariadne.Conservation.Target.count_eq,
  SHIGURE.Ariadne.Conservation.Target.read_count_le,
  SHIGURE.Ariadne.Conservation.Target.readReply,
  SHIGURE.Ariadne.Conservation.Target.readReply_apply,
  SHIGURE.Ariadne.Conservation.Target.readReply_valid,
  SHIGURE.Ariadne.Conservation.Target.read_count_eq,
  SHIGURE.Ariadne.Conservation.Target.outputTorsor,
  SHIGURE.Ariadne.Conservation.Target.classesFrom,
  SHIGURE.Ariadne.Conservation.Target.classesFrom_zero,
  SHIGURE.Ariadne.Conservation.Target.outputEquivalence,
  SHIGURE.Ariadne.Conservation.Target.automorphism_labels,
  SHIGURE.Ariadne.Conservation.Target.strict_fiber_iff,
  SHIGURE.Ariadne.Conservation.Target.strict_implies_lift,
  SHIGURE.Ariadne.Conservation.Target.translate_run,
  SHIGURE.Ariadne.Conservation.Target.transport_answer,
  SHIGURE.Ariadne.Conservation.Target.translate_correct,
  SHIGURE.Ariadne.Conservation.Target.count_le,
  SHIGURE.Ariadne.Conservation.Target.strictClass,
  SHIGURE.Ariadne.Conservation.Target.strict_zero_iff,
  SHIGURE.Ariadne.Conservation.Target.residual_iff,
  SHIGURE.Ariadne.Conservation.Target.pair_exact_iff,
  SHIGURE.Ariadne.Conservation.Target.exactPairs,
  SHIGURE.Ariadne.Conservation.Target.exactPairs_apply,
  SHIGURE.Ariadne.Conservation.Target.Example.complex,
  SHIGURE.Ariadne.Conservation.Target.Example.identity,
  SHIGURE.Ariadne.Conservation.Target.Example.comparison,
  SHIGURE.Ariadne.Conservation.Target.Example.origin,
  SHIGURE.Ariadne.Conservation.Target.Example.target,
  SHIGURE.Ariadne.Conservation.Target.Example.move,
  SHIGURE.Ariadne.Conservation.Target.Example.unique,
  SHIGURE.Ariadne.Conservation.Target.Example.equivalence,
  SHIGURE.Ariadne.Conservation.Target.Example.low,
  SHIGURE.Ariadne.Conservation.Target.Example.liftOne,
  SHIGURE.Ariadne.Conservation.Target.Example.valid_lift,
  SHIGURE.Ariadne.Conservation.Target.Example.contrast,
  SHIGURE.Ariadne.Conservation.Target.Reply,
  SHIGURE.Ariadne.Conservation.Target.Valid,
  SHIGURE.Ariadne.Conservation.Target.valid_some,
  SHIGURE.Ariadne.Conservation.Target.valid_none,
  SHIGURE.Ariadne.Conservation.Target.success,
  SHIGURE.Ariadne.Conservation.Target.failure,
  SHIGURE.Ariadne.Conservation.Target.selects_iff,
  SHIGURE.Ariadne.Conservation.Target.selects_iff_cone,
  SHIGURE.Ariadne.Conservation.Target.selects_of_equivalence,
  SHIGURE.Ariadne.Conservation.Target.Pair.request,
  SHIGURE.Ariadne.Conservation.Target.Pair.failure_pair,
  SHIGURE.Ariadne.Conservation.Target.Pair.incompatible,
  SHIGURE.Ariadne.Conservation.Target.Pair.separates,
  SHIGURE.Ariadne.Conservation.Target.Pair.optimum,
  SHIGURE.Ariadne.Conservation.Target.Pair.cost_one,
  SHIGURE.Ariadne.Conservation.Target.Pair.cost_top,
  SHIGURE.Ariadne.Conservation.Target.Pair.query_pair,
  SHIGURE.Ariadne.Conservation.Target.lifts,
  SHIGURE.Ariadne.Conservation.Target.unique_triangle,
  SHIGURE.Ariadne.Conservation.Target.preimage_unique,
  SHIGURE.Ariadne.Conservation.Target.equivalence_iff,
  SHIGURE.Ariadne.Conservation.Target.all_targets,
  SHIGURE.Ariadne.Conservation.Target.send,
  SHIGURE.Ariadne.Conservation.Target.send_none,
  SHIGURE.Ariadne.Conservation.Target.send_some,
  SHIGURE.Ariadne.Conservation.Target.send_arrow,
  SHIGURE.Ariadne.Conservation.Target.lift_iff,
  SHIGURE.Ariadne.Conservation.Target.send_valid,
  SHIGURE.Ariadne.Conservation.Target.short,
  SHIGURE.Ariadne.Conservation.Target.shortMap,
  SHIGURE.Ariadne.Conservation.Target.map,
  SHIGURE.Ariadne.Conservation.Target.map_zero_apply,
  SHIGURE.Ariadne.Conservation.Target.differential,
  SHIGURE.Ariadne.Conservation.Target.signed,
  SHIGURE.Ariadne.Conservation.Target.compatible,
  SHIGURE.Ariadne.Conservation.Target.Exact,
  SHIGURE.Ariadne.Conservation.Target.exactSolutions,
  SHIGURE.Ariadne.Conservation.Target.exactSolutions_apply,
  SHIGURE.Query.Decision.replay,
  SHIGURE.Query.Decision.replay_nil,
  SHIGURE.Query.Decision.replay_ask,
  SHIGURE.Query.Decision.translateRule,
  SHIGURE.Query.Decision.translateRule_apply,
  SHIGURE.Query.Decision.Runs.translate,
  SHIGURE.Query.Decision.translate_rule_correct,
  SHIGURE.Query.Decision.adaptiveCount_le_of_translation,
  SHIGURE.Query.Decision.adaptiveCount_eq_of_translations
]

end SHIGURE.AxiomAudit.Part6RepairTargets

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RepairTargets
