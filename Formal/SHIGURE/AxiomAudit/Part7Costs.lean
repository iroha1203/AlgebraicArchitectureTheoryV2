import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.ChangePathsCosts.AdmissiblePathsCosts
import Formal.SHIGURE.Part7.ChangePathsCosts.LoopAction
import Formal.SHIGURE.Part7.ChangePathsCosts.LoopCohomology
import Formal.SHIGURE.Part7.ChangePathsCosts.LoopCoordinates

/-! # Kernel audit for path costs and the one-loop cohomology example (Appendix E.1–E.2) -/

namespace SHIGURE.AxiomAudit.Part7Costs

open AdmissiblePathsCosts AdmissiblePathsCosts.Parallel

/-- The fixed endpoints have distance zero but the permitted family has no minimizer. -/
theorem check_unattained :
    distance fee rules Unit ℕ (fun _ => Set.univ) = 0 ∧
      distance fee rules Unit ℕ (fun _ => Set.univ) ∉ costs fee rules Unit ℕ (fun _ => Set.univ) :=
  ⟨distance_eq_zero, not_attained⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AdmissiblePathsCosts.costOrderIso,
  SHIGURE.AdmissiblePathsCosts.costOrderIso_apply,
  SHIGURE.AdmissiblePathsCosts.StepCost,
  SHIGURE.AdmissiblePathsCosts.ofInvariant,
  SHIGURE.AdmissiblePathsCosts.comparison_cost,
  SHIGURE.AdmissiblePathsCosts.stepCost_iff,
  SHIGURE.AdmissiblePathsCosts.witness_comparison_test,
  SHIGURE.AdmissiblePathsCosts.pathCost,
  SHIGURE.AdmissiblePathsCosts.position,
  SHIGURE.AdmissiblePathsCosts.fixed,
  SHIGURE.AdmissiblePathsCosts.Between,
  SHIGURE.AdmissiblePathsCosts.stationary,
  SHIGURE.AdmissiblePathsCosts.Conditions,
  SHIGURE.AdmissiblePathsCosts.costs,
  SHIGURE.AdmissiblePathsCosts.distance,
  SHIGURE.AdmissiblePathsCosts.Parallel.arrow,
  SHIGURE.AdmissiblePathsCosts.Parallel.rules,
  SHIGURE.AdmissiblePathsCosts.Parallel.fee,
  SHIGURE.AdmissiblePathsCosts.Parallel.fee_spec,
  SHIGURE.AdmissiblePathsCosts.Parallel.fee_infimum,
  SHIGURE.AdmissiblePathsCosts.Parallel.direct,
  SHIGURE.AdmissiblePathsCosts.Parallel.accept_reject,
  SHIGURE.AdmissiblePathsCosts.Parallel.arrow_injective,
  SHIGURE.AdmissiblePathsCosts.Parallel.infinite_arrows,
  SHIGURE.AdmissiblePathsCosts.Parallel.no_iso,
  SHIGURE.AdmissiblePathsCosts.Parallel.stationary_test,
  SHIGURE.AdmissiblePathsCosts.Parallel.length_eq_one,
  SHIGURE.AdmissiblePathsCosts.Parallel.costs_eq_range,
  SHIGURE.AdmissiblePathsCosts.Parallel.distance_eq_zero,
  SHIGURE.AdmissiblePathsCosts.Parallel.not_attained,
  SHIGURE.AdmissiblePathsCosts.Parallel.reverse_empty,
  SHIGURE.AdmissiblePathsCosts.Parallel.reverse_distance,
  SHIGURE.AdmissiblePathsCosts.pathCost_eq_sum,
  SHIGURE.AdmissiblePathsCosts.pathCost_ofInvariant,
  SHIGURE.AdmissiblePathsCosts.pathCost_zero,
  SHIGURE.AdmissiblePathsCosts.pathCost_one,
  SHIGURE.AdmissiblePathsCosts.pathCost_comparison,
  SHIGURE.AdmissiblePathsCosts.pathCost_fixed_comparison,
  SHIGURE.AdmissiblePathsCosts.pathCost_split,
  SHIGURE.AdmissiblePathsCosts.sourceIso,
  SHIGURE.AdmissiblePathsCosts.targetIso,
  SHIGURE.AdmissiblePathsCosts.stationary_vertex,
  SHIGURE.AdmissiblePathsCosts.evaluated,
  SHIGURE.AdmissiblePathsCosts.mem_costs_iff,
  SHIGURE.AdmissiblePathsCosts.mem_costs_evaluated_iff,
  SHIGURE.AdmissiblePathsCosts.costEvaluation,
  SHIGURE.AdmissiblePathsCosts.costs_of_evaluation,
  SHIGURE.AdmissiblePathsCosts.Parallel.charged_paths,
  SHIGURE.AdmissiblePathsCosts.distance_eq_sInf,
  SHIGURE.AdmissiblePathsCosts.distance_le,
  SHIGURE.AdmissiblePathsCosts.le_distance_iff,
  SHIGURE.AdmissiblePathsCosts.distance_lt_iff,
  SHIGURE.AdmissiblePathsCosts.distance_lt_top_iff,
  SHIGURE.AdmissiblePathsCosts.distance_eq_top_of_empty,
  SHIGURE.AdmissiblePathsCosts.distance_zero_of_stationary,
  SHIGURE.LoopCohomology.Vertex,
  SHIGURE.LoopCohomology.loop,
  SHIGURE.LoopCohomology.cells,
  SHIGURE.LoopCohomology.layout,
  SHIGURE.LoopCohomology.reference,
  SHIGURE.LoopCohomology.system,
  SHIGURE.LoopCohomology.diagram,
  SHIGURE.LoopCohomology.operation,
  SHIGURE.LoopCohomology.identity_and_constant,
  SHIGURE.LoopCohomology.commutes_iff_translation,
  SHIGURE.LoopCohomology.eq_loop,
  SHIGURE.LoopCohomology.finite_cells,
  SHIGURE.LoopCohomology.transport,
  SHIGURE.LoopCohomology.operation_apply,
  SHIGURE.LoopCohomology.identity_allowed,
  SHIGURE.LoopCohomology.constant_rejected,
  SHIGURE.LoopCohomology.allowed_iff_commutes,
  SHIGURE.LoopCohomology.allowed_iff_translation,
  SHIGURE.LoopCohomology.identity_operation,
  SHIGURE.LoopCohomology.repair_operation,
  SHIGURE.LoopCohomology.coherent,
  SHIGURE.LoopCohomology.fixed_faces,
  SHIGURE.LoopCohomology.repair_iff,
  SHIGURE.LoopCohomology.obstruction_zero,
  SHIGURE.LoopCohomology.stationary_exists,
  SHIGURE.LoopCohomology.firstCohomology,
  SHIGURE.LoopCohomology.additiveCohomology,
  SHIGURE.LoopCohomology.finrank_classes,
  SHIGURE.LoopCohomology.positive_dimension_with_admissible_identity,
  SHIGURE.LoopCohomology.vertices,
  SHIGURE.LoopCohomology.edges,
  SHIGURE.LoopCohomology.faces,
  SHIGURE.LoopCohomology.vertexD,
  SHIGURE.LoopCohomology.edgeD,
  SHIGURE.LoopCohomology.Classes,
  SHIGURE.LoopCohomology.readClasses,
  SHIGURE.LoopCohomology.fullSpace,
  SHIGURE.LoopCohomology.edges_eq_top,
  SHIGURE.LoopCohomology.vertices_eq_top,
  SHIGURE.LoopCohomology.vertexCoordinate,
  SHIGURE.LoopCohomology.edgeCoordinate,
  SHIGURE.LoopCohomology.faces_eq_bot,
  SHIGURE.LoopCohomology.vertexD_zero,
  SHIGURE.LoopCohomology.edgeD_zero,
  SHIGURE.LoopCohomology.cycleD_zero
]

end SHIGURE.AxiomAudit.Part7Costs

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Costs
