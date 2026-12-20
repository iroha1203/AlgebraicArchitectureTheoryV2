import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Strata.Counts
import Formal.SHIGURE.Part6.RepairObservation.Strata.Example
import Formal.SHIGURE.Part6.RepairObservation.Strata.Fiber
import Formal.SHIGURE.Part6.RepairObservation.Strata.Geometric
import Formal.SHIGURE.Part6.RepairObservation.Strata.Input
import Formal.SHIGURE.Part6.RepairObservation.Strata.Joint
import Formal.SHIGURE.Part6.RepairObservation.Strata.Kernel
import Formal.SHIGURE.Part6.RepairObservation.Strata.Network
import Formal.SHIGURE.Part6.RepairObservation.Strata.OneQuery
import Formal.SHIGURE.Part6.RepairObservation.Strata.Optimum
import Formal.SHIGURE.Part6.RepairObservation.Strata.Partition
import Formal.SHIGURE.Part6.RepairObservation.Strata.Problem
import Formal.SHIGURE.Part6.RepairObservation.Strata.Recovery
import Formal.SHIGURE.Part6.RepairObservation.Strata.Scalar
import Formal.SHIGURE.Part6.RepairObservation.Strata.Screen
import Formal.SHIGURE.Part6.RepairObservation.Strata.States
import Formal.SHIGURE.Part6.RepairObservation.Strata.Tuples

/-! # Kernel audit for constructible partitions of observation profiles -/

namespace SHIGURE.AxiomAudit.Part6RepairStrata

open Ariadne.Specialization

/-- Theorem 21.12. The rank test distinguishes the two costs in Example 21.14. -/
theorem check_jump (k : Type) [Field k] (s : Set Unit) :
    let T := ((family k).equations layout Set.univ).bundle oneRow s
    (T.atPoint (generic k)).ranks ≠ (T.atPoint (origin k)).ranks :=
  ranks_jump k s

#shigure_assert_standard_axioms_of [
  SHIGURE.RepairCharts.Equations.decision_infinite,
  SHIGURE.RepairCharts.Equations.numerical_infinite,
  SHIGURE.RepairCharts.Equations.cost_range,
  SHIGURE.Ariadne.Specialization.exceptional_system,
  SHIGURE.Ariadne.Specialization.ordinary_system,
  SHIGURE.Ariadne.Specialization.profile_costs,
  SHIGURE.Ariadne.Specialization.profile_jump,
  SHIGURE.Ariadne.Specialization.rank_pair,
  SHIGURE.Ariadne.Specialization.ranks_jump,
  SHIGURE.RepairCharts.Equations.observe_iff,
  SHIGURE.RepairCharts.Equations.measurement_iff,
  SHIGURE.RepairCharts.Equations.hidden_eq,
  SHIGURE.RepairCharts.Equations.same_iff,
  SHIGURE.Ariadne.Regular.Data.chosen_profiles,
  SHIGURE.RepairCharts.InputState,
  SHIGURE.RepairCharts.RankData.state,
  SHIGURE.RepairCharts.Equations.Feasible,
  SHIGURE.RepairCharts.Equations.nonempty_rank,
  SHIGURE.RepairCharts.Equations.feasible_rank,
  SHIGURE.RepairCharts.Equations.empty_iff,
  SHIGURE.RepairCharts.Equations.impossible_iff,
  SHIGURE.RepairCharts.Equations.soluble_iff,
  SHIGURE.RepairCharts.Equations.bundle_state,
  SHIGURE.Ariadne.Regular.Data.profileAt,
  SHIGURE.Ariadne.Regular.Data.profileAt_eq,
  SHIGURE.Ariadne.Regular.Data.common,
  SHIGURE.Ariadne.Regular.Data.common_spec,
  SHIGURE.Ariadne.Regular.Data.joint,
  SHIGURE.RepairCharts.Equations.decision_kernel_rank,
  SHIGURE.RepairCharts.Equations.numerical_kernel_rank,
  SHIGURE.RepairCharts.Equations.decides_rank,
  SHIGURE.RepairCharts.Equations.corrects_rank,
  SHIGURE.Ariadne.Regular.Data.selected_questions,
  SHIGURE.Ariadne.Regular.Data.query_input,
  SHIGURE.Ariadne.Regular.Data.actual_reply,
  SHIGURE.Ariadne.Regular.Data.actual_agreement,
  SHIGURE.Ariadne.Regular.Data.correction_laws,
  SHIGURE.Ariadne.Regular.Data.decision_repair,
  SHIGURE.Ariadne.Regular.Data.failure_repair,
  SHIGURE.Ariadne.Specialization.system_collision,
  SHIGURE.Ariadne.Specialization.decision_names,
  SHIGURE.Ariadne.Specialization.numerical_names,
  SHIGURE.Ariadne.Specialization.decision_rank_test,
  SHIGURE.Ariadne.Specialization.numerical_rank_test,
  SHIGURE.RepairCharts.Profile,
  SHIGURE.RepairCharts.Profile.state,
  SHIGURE.RepairCharts.Profile.decides,
  SHIGURE.RepairCharts.Profile.corrects,
  SHIGURE.RepairCharts.Profile.costs,
  SHIGURE.RepairCharts.Profile.ofRanks,
  SHIGURE.RepairCharts.Equations.profile,
  SHIGURE.RepairCharts.Equations.soluble_costs,
  SHIGURE.RepairCharts.Equations.costs_minimum,
  SHIGURE.RepairCharts.Equations.costs_ranks,
  SHIGURE.RepairCharts.Equations.profile_eq,
  SHIGURE.RepairCharts.combined,
  SHIGURE.RepairCharts.strata,
  SHIGURE.RepairCharts.same_profile,
  SHIGURE.RepairCharts.strata_spec,
  SHIGURE.RepairCharts.Equations.Coordinates,
  SHIGURE.RepairCharts.Equations.coordinate,
  SHIGURE.RepairCharts.Equations.bundle,
  SHIGURE.RepairCharts.Equations.map_bundle,
  SHIGURE.RepairCharts.Equations.bundle_atPoint,
  SHIGURE.RepairCharts.Equations.inputs,
  SHIGURE.RepairCharts.Equations.shape,
  SHIGURE.RepairCharts.Equations.question,
  SHIGURE.RepairCharts.Equations.ask,
  SHIGURE.RepairCharts.Equations.question_apply,
  SHIGURE.RepairCharts.Equations.observe_apply,
  SHIGURE.RepairCharts.Equations.problem,
  SHIGURE.RepairCharts.Equations.decision,
  SHIGURE.RepairCharts.Equations.numerical,
  SHIGURE.RepairCharts.Equations.costs,
  SHIGURE.Ariadne.Regular.Data.kernel_of_profile,
  SHIGURE.Ariadne.Regular.Data.repair_of_profile,
  SHIGURE.Ariadne.Specialization.oneRow,
  SHIGURE.Ariadne.Specialization.system,
  SHIGURE.Ariadne.Specialization.point,
  SHIGURE.Ariadne.Specialization.point_eq,
  SHIGURE.Ariadne.Specialization.system_reply,
  SHIGURE.Ariadne.Specialization.system_solvable,
  SHIGURE.Ariadne.Specialization.system_decision,
  SHIGURE.Ariadne.Specialization.system_numerical,
  SHIGURE.Ariadne.Specialization.system_feasible,
  SHIGURE.RepairCharts.RankData.Decides,
  SHIGURE.RepairCharts.RankData.Corrects,
  SHIGURE.RepairCharts.Equations.no_reference,
  SHIGURE.RepairCharts.Equations.empty_fiber,
  SHIGURE.RepairCharts.Equations.impossible_fiber,
  SHIGURE.RepairCharts.Equations.decision_test,
  SHIGURE.RepairCharts.Equations.numerical_test,
  SHIGURE.RepairCharts.Constants.system,
  SHIGURE.RepairCharts.Constants.input,
  SHIGURE.RepairCharts.Constants.soluble,
  SHIGURE.RepairCharts.Constants.empty,
  SHIGURE.RepairCharts.Constants.impossible,
  SHIGURE.RepairCharts.Constants.feasible,
  SHIGURE.RepairCharts.Constants.feasible_pair,
  SHIGURE.RepairCharts.Constants.contrast,
  SHIGURE.RepairCharts.Tuples.system,
  SHIGURE.RepairCharts.Tuples.input,
  SHIGURE.RepairCharts.Tuples.soluble,
  SHIGURE.RepairCharts.Tuples.read,
  SHIGURE.RepairCharts.Tuples.enough,
  SHIGURE.RepairCharts.Tuples.all_needed,
  SHIGURE.RepairCharts.Tuples.grouped,
  SHIGURE.RepairCharts.Tuples.separate
]

end SHIGURE.AxiomAudit.Part6RepairStrata

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RepairStrata
