import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.ChangePathsCosts.FiniteGraphOptimization
import Formal.SHIGURE.Part7.ChangePathsCosts.FiniteGraphOptimizationExamples

/-! # Kernel audit for finite multigraph optimization (Theorem E.5) -/

namespace SHIGURE.AxiomAudit.Part7Optimal

open FiniteGraphOptimization Quiver

/-- Failure is exactly the absence of a path with admissible width. -/
theorem check_search {S : Type*} [Quiver S] [FinEnum S] [∀ s t : S, FinEnum (s ⟶ t)]
    (g : Labels S) (a b : S) (w : ℕ) :
    g.solve a b w = none ↔ ¬ ∃ p : Path a b, g.widthMax p ≤ w :=
  g.solve_eq_none_iff

#shigure_assert_standard_axioms_of [
  SHIGURE.FiniteGraphOptimization.Labels.widthMax,
  SHIGURE.FiniteGraphOptimization.Labels.peak,
  SHIGURE.FiniteGraphOptimization.Labels.cost,
  SHIGURE.FiniteGraphOptimization.Labels.boundedPaths,
  SHIGURE.FiniteGraphOptimization.Labels.candidates,
  SHIGURE.FiniteGraphOptimization.Labels.leastPeakPath,
  SHIGURE.FiniteGraphOptimization.Labels.shortest,
  SHIGURE.FiniteGraphOptimization.Labels.distance,
  SHIGURE.FiniteGraphOptimization.Labels.solve,
  SHIGURE.FiniteGraphOptimization.Labels.result,
  SHIGURE.FiniteGraphOptimization.Labels.kept,
  SHIGURE.FiniteGraphOptimization.Labels.induced,
  SHIGURE.FiniteGraphOptimization.Labels.generator,
  SHIGURE.FiniteGraphOptimization.Labels.edgeTable,
  SHIGURE.FiniteGraphOptimization.Labels.optimalGraph,
  SHIGURE.FiniteGraphOptimization.Labels.generatorStates,
  SHIGURE.FiniteGraphOptimization.Labels.generatorArrows,
  SHIGURE.FiniteGraphOptimization.Labels.vertex,
  SHIGURE.FiniteGraphOptimization.Labels.inclusion,
  SHIGURE.FiniteGraphOptimization.Labels.finite_iff_enumerable,
  SHIGURE.FiniteGraphOptimization.Labels.widthMax_cons,
  SHIGURE.FiniteGraphOptimization.Labels.peak_cons,
  SHIGURE.FiniteGraphOptimization.Labels.cost_cons,
  SHIGURE.FiniteGraphOptimization.Labels.cost_eq_addWeight,
  SHIGURE.FiniteGraphOptimization.Labels.peak_le_iff,
  SHIGURE.FiniteGraphOptimization.Labels.peak_attained,
  SHIGURE.FiniteGraphOptimization.Labels.start_le_peak,
  SHIGURE.FiniteGraphOptimization.Labels.end_le_peak,
  SHIGURE.FiniteGraphOptimization.Labels.widthMax_comp,
  SHIGURE.FiniteGraphOptimization.Labels.widthMax_le_iff,
  SHIGURE.FiniteGraphOptimization.Labels.peak_comp,
  SHIGURE.FiniteGraphOptimization.Labels.cost_comp,
  SHIGURE.FiniteGraphOptimization.Labels.exists_simple,
  SHIGURE.FiniteGraphOptimization.Labels.mem_boundedPaths,
  SHIGURE.FiniteGraphOptimization.Labels.simple_length_le,
  SHIGURE.FiniteGraphOptimization.Labels.mem_candidates,
  SHIGURE.FiniteGraphOptimization.Labels.leastPeakPath_eq_none_iff,
  SHIGURE.FiniteGraphOptimization.Labels.leastPeakPath_spec,
  SHIGURE.FiniteGraphOptimization.Labels.shortest_eq_none_iff,
  SHIGURE.FiniteGraphOptimization.Labels.shortest_spec,
  SHIGURE.FiniteGraphOptimization.Labels.distance_eq_none_iff,
  SHIGURE.FiniteGraphOptimization.Labels.distance_eq_some_iff,
  SHIGURE.FiniteGraphOptimization.Labels.distance_self,
  SHIGURE.FiniteGraphOptimization.Labels.solve_eq_none_iff,
  SHIGURE.FiniteGraphOptimization.Labels.solve_spec,
  SHIGURE.FiniteGraphOptimization.Labels.result_eq_none_iff,
  SHIGURE.FiniteGraphOptimization.Labels.result_self,
  SHIGURE.FiniteGraphOptimization.Labels.optimalGraph_eq_none_iff,
  SHIGURE.FiniteGraphOptimization.Labels.mem_kept_iff,
  SHIGURE.FiniteGraphOptimization.Labels.distance_split,
  SHIGURE.FiniteGraphOptimization.Labels.distance_cons_of_mem_kept,
  SHIGURE.FiniteGraphOptimization.Labels.generated_prefix,
  SHIGURE.FiniteGraphOptimization.Labels.generated_iff,
  SHIGURE.FiniteGraphOptimization.Labels.generator_finite,
  SHIGURE.FiniteGraphOptimization.Labels.finite_graph_optimization,
  SHIGURE.FiniteGraphOptimization.Labels.parallel,
  SHIGURE.FiniteGraphOptimization.Labels.twoStates,
  SHIGURE.FiniteGraphOptimization.Labels.two_states_width_peak,
  SHIGURE.FiniteGraphOptimization.Labels.two_states_distance,
  SHIGURE.FiniteGraphOptimization.Labels.two_states_kept,
  SHIGURE.FiniteGraphOptimization.Labels.crossingWithLoops,
  SHIGURE.FiniteGraphOptimization.Labels.two_states_empty_word,
  SHIGURE.FiniteGraphOptimization.Labels.two_states_all_repetitions,
  SHIGURE.FiniteGraphOptimization.Labels.direct,
  SHIGURE.FiniteGraphOptimization.Labels.threeStates,
  SHIGURE.FiniteGraphOptimization.Labels.three_states_peak_before_cost
]

end SHIGURE.AxiomAudit.Part7Optimal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Optimal
