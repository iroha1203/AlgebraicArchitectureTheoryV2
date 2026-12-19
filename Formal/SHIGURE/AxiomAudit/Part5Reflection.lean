import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Operations.CircuitDifference
import Formal.SHIGURE.Part5.Operations.CircuitFixed
import Formal.SHIGURE.Part5.Operations.CircuitHidden
import Formal.SHIGURE.Part5.Operations.CircuitInteger
import Formal.SHIGURE.Part5.Operations.CircuitPair
import Formal.SHIGURE.Part5.Operations.CircuitRepair
import Formal.SHIGURE.Part5.Operations.GraphBridge
import Formal.SHIGURE.Part5.Operations.GraphCorrection
import Formal.SHIGURE.Part5.Operations.GraphCycleSum
import Formal.SHIGURE.Part5.Operations.GraphForest
import Formal.SHIGURE.Part5.Operations.GraphHidden
import Formal.SHIGURE.Part5.Operations.GraphOffTree
import Formal.SHIGURE.Part5.Operations.GraphPotential
import Formal.SHIGURE.Part5.Operations.GraphReflect
import Formal.SHIGURE.Part5.Operations.GraphSingle
import Formal.SHIGURE.Part5.Operations.GraphSum
import Formal.SHIGURE.Part5.Operations.GraphTestReflect
import Formal.SHIGURE.Part5.Operations.GraphTreeSum

/-! # 定理16.13 の整数補正と例16.14の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Reflection

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Operation.Circuit.doubleInput,
  SHIGURE.Diagnostic.Operation.Circuit.double_visible,
  SHIGURE.Diagnostic.Operation.Circuit.gap,
  SHIGURE.Diagnostic.Operation.Circuit.gap_zero,
  SHIGURE.Diagnostic.Operation.Circuit.gap_off,
  SHIGURE.Diagnostic.Operation.Circuit.gap_cycle,
  SHIGURE.Diagnostic.Operation.Circuit.read_gap,
  SHIGURE.Diagnostic.Operation.Circuit.gap_failure,
  SHIGURE.Diagnostic.Operation.Circuit.fixed_endpoints_counterexample,
  SHIGURE.Diagnostic.Operation.Circuit.hidden,
  SHIGURE.Diagnostic.Operation.Circuit.hidden_vertex_visible,
  SHIGURE.Diagnostic.Operation.Circuit.hidden_edge_visible_iff,
  SHIGURE.Diagnostic.Operation.Circuit.not_isBridge_zero,
  SHIGURE.Diagnostic.Operation.Circuit.hidden_not_visible,
  SHIGURE.Diagnostic.Operation.Circuit.hidden_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.integer,
  SHIGURE.Diagnostic.Operation.Circuit.integer_apply,
  SHIGURE.Diagnostic.Operation.Circuit.integer_step,
  SHIGURE.Diagnostic.Operation.Circuit.pulse_apply,
  SHIGURE.Diagnostic.Operation.Circuit.integer_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.total,
  SHIGURE.Diagnostic.Operation.Circuit.total_apply,
  SHIGURE.Diagnostic.Operation.Circuit.total_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.pairEquiv,
  SHIGURE.Diagnostic.Operation.Circuit.pairEquiv_step_false,
  SHIGURE.Diagnostic.Operation.Circuit.pairEquiv_step_true,
  SHIGURE.Diagnostic.Operation.Circuit.pairEquiv_symm_apply,
  SHIGURE.Diagnostic.Operation.Circuit.readout_pairEquiv_symm,
  SHIGURE.Diagnostic.Operation.Circuit.pairEquiv_difference,
  SHIGURE.Diagnostic.Operation.Circuit.pair_difference_ne_zero,
  SHIGURE.Diagnostic.Operation.Circuit.balanced,
  SHIGURE.Diagnostic.Operation.Circuit.fixState,
  SHIGURE.Diagnostic.Operation.Circuit.integer_balanced,
  SHIGURE.Diagnostic.Operation.Circuit.integer_fixState,
  SHIGURE.Diagnostic.Operation.Circuit.total_balanced,
  SHIGURE.Diagnostic.Operation.Circuit.fixState_diff,
  SHIGURE.Diagnostic.Operation.Circuit.fixed,
  SHIGURE.Diagnostic.Operation.Circuit.both_zero,
  SHIGURE.Diagnostic.Operation.reachable_deleteEdges_of_not_isBridge,
  SHIGURE.Diagnostic.Operation.isBridge_iff_card_connectedComponent_lt_deleteEdges,
  SHIGURE.Diagnostic.Operation.correction,
  SHIGURE.Diagnostic.Operation.correction_apply,
  SHIGURE.Diagnostic.Operation.correction_root,
  SHIGURE.Diagnostic.Operation.diff_correction,
  SHIGURE.Diagnostic.Operation.walkSum_eq_sub_of_mem_edges,
  SHIGURE.Diagnostic.Operation.not_isBridge_of_mem_cycle,
  SHIGURE.Diagnostic.Operation.walkSum_eq_zero_of_isCycle,
  SHIGURE.Diagnostic.Operation.intCast_walkSum,
  SHIGURE.Diagnostic.Operation.int_walkSum_eq_zero_of_isCycle,
  SHIGURE.Diagnostic.Operation.forest,
  SHIGURE.Diagnostic.Operation.forest_le,
  SHIGURE.Diagnostic.Operation.forest_isAcyclic,
  SHIGURE.Diagnostic.Operation.forest_reachable_eq,
  SHIGURE.Diagnostic.Operation.forest_isTree,
  SHIGURE.Diagnostic.Operation.root,
  SHIGURE.Diagnostic.Operation.root_reachable,
  SHIGURE.Diagnostic.Operation.root_eq_of_reachable,
  SHIGURE.Diagnostic.Operation.root_root,
  SHIGURE.Diagnostic.Operation.branch,
  SHIGURE.Diagnostic.Operation.branch_root,
  SHIGURE.Diagnostic.Operation.exists_diag_zero_obstruction_ne_zero_of_hidden,
  SHIGURE.Diagnostic.Operation.exists_isCycle_of_not_forest_adj,
  SHIGURE.Diagnostic.Operation.treeSum_sub_of_cycle_sum_zero,
  SHIGURE.Diagnostic.Operation.int_treeSum_sub_of_nonbridge,
  SHIGURE.Diagnostic.Operation.int_treeSum_sub_of_edge_potential,
  SHIGURE.Diagnostic.Operation.treeSum_sub_readout,
  SHIGURE.Diagnostic.Operation.reflection,
  SHIGURE.Diagnostic.Operation.execute_correction,
  SHIGURE.Diagnostic.Operation.reflection_iff,
  SHIGURE.Diagnostic.Operation.walkSum_eq_zero_of_single_notMem,
  SHIGURE.Diagnostic.Operation.exists_isCycle_walkSum_eq_of_single,
  SHIGURE.Diagnostic.Operation.not_exists_sub_eq_of_single,
  SHIGURE.Diagnostic.Operation.walkSum,
  SHIGURE.Diagnostic.Operation.walkSum_nil,
  SHIGURE.Diagnostic.Operation.walkSum_cons,
  SHIGURE.Diagnostic.Operation.walkSum_concat,
  SHIGURE.Diagnostic.Operation.Circuit.visible,
  SHIGURE.Diagnostic.Operation.Circuit.not_correctable,
  SHIGURE.Diagnostic.Operation.Circuit.correct_zero,
  SHIGURE.Diagnostic.Operation.treeSum,
  SHIGURE.Diagnostic.Operation.walkSum_copy,
  SHIGURE.Diagnostic.Operation.treeSum_root,
  SHIGURE.Diagnostic.Operation.treeSum_sub_of_forest_adj
]

end SHIGURE.AxiomAudit.Part5Reflection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Reflection
