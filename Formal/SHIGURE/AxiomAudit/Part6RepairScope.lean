import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Scope.Block
import Formal.SHIGURE.Part6.RepairObservation.Scope.Formula
import Formal.SHIGURE.Part6.RepairObservation.Scope.Free
import Formal.SHIGURE.Part6.RepairObservation.Scope.Inclusion
import Formal.SHIGURE.Part6.RepairObservation.Scope.Matrix
import Formal.SHIGURE.Part6.RepairObservation.Scope.Native
import Formal.SHIGURE.Part6.RepairObservation.Scope.Network
import Formal.SHIGURE.Part6.RepairObservation.Scope.Rank
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Arbitrary
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Constant
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Coordinate
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Cost
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Counts
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Free
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.One
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Right
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Sum
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Tests

/-! # Kernel audit for scope extension and the free linear query bound -/

namespace SHIGURE.AxiomAudit.Part6RepairScope

open Correction.ScopeExamples

/-- Theorem 21.15. Three coordinate queries disappear after adding one dimension. -/
theorem check_drop : added (ZMod 2) 3 = 1 ∧ dropCount (ZMod 2) 3 = 3 :=
  ⟨three_drop.1, three_drop.2.1⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.RepairCharts.fromRows_rank,
  SHIGURE.RepairCharts.fromBlocks_rank,
  SHIGURE.Correction.coordinates_comp,
  SHIGURE.Correction.coordinates_kernel,
  SHIGURE.Correction.coordinates_hidden,
  SHIGURE.Correction.coordinates_range,
  SHIGURE.Correction.decision_count_matrix,
  SHIGURE.Correction.numerical_count_matrix,
  SHIGURE.Correction.decision_count_dual,
  SHIGURE.Correction.numerical_count_dual,
  SHIGURE.Correction.ranks_le_counts,
  SHIGURE.Correction.solvable_of_range_le,
  SHIGURE.Correction.ker_direction_mono,
  SHIGURE.Correction.decisions_subset,
  SHIGURE.Correction.numerical_sets_eq,
  SHIGURE.Correction.decision_count_anti,
  SHIGURE.Correction.numerical_count_eq,
  SHIGURE.RepairCharts.Equations.direction_rank,
  SHIGURE.RepairCharts.Equations.input_rank,
  SHIGURE.RepairCharts.Equations.decision_count_dual,
  SHIGURE.RepairCharts.Equations.numerical_count_dual,
  SHIGURE.Ariadne.Freeze.edgeD_range_mono,
  SHIGURE.Ariadne.InputFamily.scope_sufficient,
  SHIGURE.Ariadne.InputFamily.scope_counts,
  SHIGURE.Ariadne.InputFamily.scope_ranks,
  SHIGURE.Ariadne.Regular.enabled_mono,
  SHIGURE.Ariadne.Regular.Data.selected_range_mono,
  SHIGURE.Ariadne.Regular.Data.scope_costs,
  SHIGURE.Ariadne.Regular.Data.scope_rank_costs,
  SHIGURE.Correction.finrank_image_add_kernel,
  SHIGURE.Correction.finrank_sup_image,
  SHIGURE.Correction.finrank_sup_direction,
  SHIGURE.Correction.ScopeExamples.second_rank,
  SHIGURE.Correction.ScopeExamples.offset_after_free,
  SHIGURE.Correction.ScopeExamples.offset_free_counts,
  SHIGURE.Correction.ScopeExamples.strict_increase,
  SHIGURE.Correction.ScopeExamples.second,
  SHIGURE.Correction.ScopeExamples.offset,
  SHIGURE.Correction.ScopeExamples.offset_rhs,
  SHIGURE.Correction.ScopeExamples.offset_impossible,
  SHIGURE.Correction.ScopeExamples.offset_output,
  SHIGURE.Correction.ScopeExamples.before_counts,
  SHIGURE.Correction.ScopeExamples.second_injective,
  SHIGURE.Correction.ScopeExamples.offset_counts,
  SHIGURE.Correction.ScopeExamples.unread_pair,
  SHIGURE.Correction.ScopeExamples.coordinate_iff,
  SHIGURE.Correction.ScopeExamples.coordinate_min,
  SHIGURE.Correction.ScopeExamples.sum_decision_fixed,
  SHIGURE.Correction.ScopeExamples.sum_decision_released,
  SHIGURE.Correction.ScopeExamples.sum_numerical_fixed,
  SHIGURE.Correction.ScopeExamples.sum_numerical_released,
  SHIGURE.Correction.ScopeExamples.added,
  SHIGURE.Correction.ScopeExamples.added_one,
  SHIGURE.Correction.ScopeExamples.added_space,
  SHIGURE.Correction.ScopeExamples.dropCount,
  SHIGURE.Correction.ScopeExamples.drop_eq,
  SHIGURE.Correction.ScopeExamples.unbounded_drop,
  SHIGURE.Correction.ScopeExamples.no_dimension_bound,
  SHIGURE.Correction.ScopeExamples.all_inputs,
  SHIGURE.Correction.ScopeExamples.origin_fixed,
  SHIGURE.Correction.ScopeExamples.fixed_test,
  SHIGURE.Correction.ScopeExamples.fixed_decision,
  SHIGURE.Correction.ScopeExamples.fixed_numerical,
  SHIGURE.Correction.ScopeExamples.released_decision,
  SHIGURE.Correction.ScopeExamples.released_numerical,
  SHIGURE.Correction.ScopeExamples.dualMenu,
  SHIGURE.Correction.ScopeExamples.total_surjective,
  SHIGURE.Correction.ScopeExamples.total_rank,
  SHIGURE.Correction.ScopeExamples.total_direction_rank,
  SHIGURE.Correction.ScopeExamples.total_question,
  SHIGURE.Correction.ScopeExamples.total_free,
  SHIGURE.Correction.ScopeExamples.free_counts,
  SHIGURE.Correction.ScopeExamples.readOne,
  SHIGURE.Correction.ScopeExamples.one_iff,
  SHIGURE.Correction.ScopeExamples.one_min,
  SHIGURE.Correction.ScopeExamples.scalar_origin,
  SHIGURE.Correction.ScopeExamples.scalar_iff,
  SHIGURE.Correction.ScopeExamples.scalar_counts,
  SHIGURE.Correction.ScopeExamples.fixed,
  SHIGURE.Correction.ScopeExamples.released,
  SHIGURE.Correction.ScopeExamples.fixed_range,
  SHIGURE.Correction.ScopeExamples.released_range,
  SHIGURE.Correction.ScopeExamples.expands,
  SHIGURE.Correction.ScopeExamples.fixed_iff,
  SHIGURE.Correction.ScopeExamples.fixed_direction,
  SHIGURE.Correction.ScopeExamples.released_valid,
  SHIGURE.Correction.ScopeExamples.released_iff,
  SHIGURE.Correction.ScopeExamples.released_solvable,
  SHIGURE.Correction.ScopeExamples.decideCost,
  SHIGURE.Correction.ScopeExamples.numberCost,
  SHIGURE.Correction.ScopeExamples.coord,
  SHIGURE.Correction.ScopeExamples.total,
  SHIGURE.Correction.ScopeExamples.coord_apply,
  SHIGURE.Correction.ScopeExamples.total_apply,
  SHIGURE.Correction.ScopeExamples.total_single,
  SHIGURE.Correction.ScopeExamples.unread,
  SHIGURE.Correction.ScopeExamples.sum_solvable,
  SHIGURE.Correction.ScopeExamples.single_impossible,
  SHIGURE.Correction.ScopeExamples.sum_answer,
  SHIGURE.Correction.ScopeExamples.three_sum,
  SHIGURE.Correction.ScopeExamples.three_test,
  SHIGURE.Correction.ScopeExamples.three_output,
  SHIGURE.Correction.ScopeExamples.three_counts,
  SHIGURE.Correction.ScopeExamples.three_drop,
  SHIGURE.Correction.ScopeExamples.three_free,
  SHIGURE.Correction.ScopeExamples.three_rank
]

end SHIGURE.AxiomAudit.Part6RepairScope

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RepairScope
