import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Plans.Branches
import Formal.SHIGURE.Part6.RepairObservation.Plans.Certificate
import Formal.SHIGURE.Part6.RepairObservation.Plans.Counterexample
import Formal.SHIGURE.Part6.RepairObservation.Plans.Decoders
import Formal.SHIGURE.Part6.RepairObservation.Plans.Dual
import Formal.SHIGURE.Part6.RepairObservation.Plans.Exact
import Formal.SHIGURE.Part6.RepairObservation.Plans.Known
import Formal.SHIGURE.Part6.RepairObservation.Plans.Minimum
import Formal.SHIGURE.Part6.RepairObservation.Plans.Negative
import Formal.SHIGURE.Part6.RepairObservation.Plans.Outcome
import Formal.SHIGURE.Part6.RepairObservation.Plans.Replies
import Formal.SHIGURE.Part6.RepairObservation.Plans.Scalar
import Formal.SHIGURE.Part6.RepairObservation.Plans.Schedule
import Formal.SHIGURE.Part6.RepairObservation.Plans.Tables
import Formal.SHIGURE.Part6.RepairObservation.Plans.Zero
import Formal.SHIGURE.Part6.RepairObservation.Restore.Action
import Formal.SHIGURE.Part6.RepairObservation.Restore.Actual
import Formal.SHIGURE.Part6.RepairObservation.Restore.Columns
import Formal.SHIGURE.Part6.RepairObservation.Restore.Connection
import Formal.SHIGURE.Part6.RepairObservation.Restore.Decoder
import Formal.SHIGURE.Part6.RepairObservation.Restore.Dual
import Formal.SHIGURE.Part6.RepairObservation.Restore.Equation
import Formal.SHIGURE.Part6.RepairObservation.Restore.Examples
import Formal.SHIGURE.Part6.RepairObservation.Restore.Failure
import Formal.SHIGURE.Part6.RepairObservation.Restore.Network
import Formal.SHIGURE.Part6.RepairObservation.Restore.Primitive
import Formal.SHIGURE.Part6.RepairObservation.Restore.Result
import Formal.SHIGURE.Part6.RepairObservation.Restore.Tables
import Formal.SHIGURE.Part6.RepairObservation.Restore.Values

/-! # Kernel audit for optimal procedures and reconstruction of primitive repairs -/

namespace SHIGURE.AxiomAudit.Part6RepairProcedures

/-- Proposition 21.9. The scalar equation with no readings has no common result. -/
theorem check_scalar (K : Type) [Field K] [DecidableEq K] :
    ∃ v u, Correction.Effective.solveNumerical
        (1 : Smith.Mat K 1 1) 1 0 (0 : Smith.Mat K 0 1) 0 (0 : Matrix Empty (Fin 1) K)
        [] (fun j => j.elim) = .inl (v, u) ∧ u ≠ 0 ∧
      ¬ ∃ z, (Correction.Effective.Scalar.data K).E.Valid v z ∧
        (Correction.Effective.Scalar.data K).E.Valid (v + u) z :=
  Correction.Effective.Scalar.numerical_counterexample K

#shigure_assert_standard_axioms_of [
  SHIGURE.Correction.Effective.field_empty,
  SHIGURE.Correction.Effective.field_of_known,
  SHIGURE.Correction.Effective.field_insoluble,
  SHIGURE.Correction.Effective.fromScan_selected,
  SHIGURE.Query.Enumeration.Decodes.executed,
  SHIGURE.Correction.Effective.tableDual,
  SHIGURE.Correction.Effective.solveNumerical_dual,
  SHIGURE.Correction.Effective.solveDecision_dual,
  SHIGURE.Correction.Effective.Data.rejected_decision,
  SHIGURE.Correction.Effective.Data.rejected_numerical,
  SHIGURE.Correction.Effective.Data.decisionDecoder,
  SHIGURE.Correction.Effective.Data.numericalDecoder,
  SHIGURE.Correction.Effective.Data.matches_record,
  SHIGURE.Correction.Effective.Data.decodes_decision,
  SHIGURE.Correction.Effective.Data.decodes_numerical,
  SHIGURE.Correction.Effective.Data.historyDual,
  SHIGURE.Correction.Effective.Data.historyDual_uniform,
  SHIGURE.Correction.Effective.Data.historyDual_selected,
  SHIGURE.Correction.Effective.Data.historyDual_decision,
  SHIGURE.Correction.Effective.Data.historyDual_numerical,
  SHIGURE.Correction.Effective.probes,
  SHIGURE.Correction.Effective.probes_apply,
  SHIGURE.Correction.Effective.Data.linear_hidden,
  SHIGURE.Correction.Effective.Data.linear_decision,
  SHIGURE.Correction.Effective.Data.linear_numerical,
  SHIGURE.Correction.Effective.Data.field_decision,
  SHIGURE.Correction.Effective.Data.field_numerical,
  SHIGURE.Correction.Effective.problem,
  SHIGURE.Correction.Effective.inputs,
  SHIGURE.Correction.Effective.fieldDecision,
  SHIGURE.Correction.Effective.fieldNumerical,
  SHIGURE.Correction.Effective.fieldDecision_decodes,
  SHIGURE.Correction.Effective.fieldNumerical_decodes,
  SHIGURE.Correction.Effective.decisionPlan,
  SHIGURE.Correction.Effective.numericalPlan,
  SHIGURE.Correction.Effective.decisionPlan_some,
  SHIGURE.Correction.Effective.numericalPlan_some,
  SHIGURE.Correction.Effective.decisionPlan_runs,
  SHIGURE.Correction.Effective.numericalPlan_runs,
  SHIGURE.Correction.Effective.decisionPlan_none,
  SHIGURE.Correction.Effective.numericalPlan_none,
  SHIGURE.Correction.Effective.decisionPair,
  SHIGURE.Correction.Effective.numericalPair,
  SHIGURE.Correction.Effective.decisionPlan_counterexample,
  SHIGURE.Correction.Effective.numericalPlan_counterexample,
  SHIGURE.Correction.Effective.outcome,
  SHIGURE.Correction.Effective.outcome_positive,
  SHIGURE.Correction.Effective.outcome_negative,
  SHIGURE.Correction.Effective.replies,
  SHIGURE.Correction.Effective.replies_of_mem,
  SHIGURE.Correction.Effective.replies_record,
  SHIGURE.Correction.Effective.Scalar.decision_program,
  SHIGURE.Correction.Effective.Scalar.no_program,
  SHIGURE.Correction.Effective.Scalar.numerical_counterexample,
  SHIGURE.Correction.Effective.constant,
  SHIGURE.Correction.Effective.decodes_constant,
  SHIGURE.Correction.Effective.fromScan,
  SHIGURE.Correction.Effective.fromScan_none_iff,
  SHIGURE.Correction.Effective.decodes_fromScan,
  SHIGURE.Correction.Effective.solveDecision,
  SHIGURE.Correction.Effective.solveNumerical,
  SHIGURE.Correction.Effective.solveDecision_positive,
  SHIGURE.Correction.Effective.solveNumerical_positive,
  SHIGURE.Correction.Effective.solveDecision_negative,
  SHIGURE.Correction.Effective.solveNumerical_negative,
  SHIGURE.Correction.Effective.orders_empty_first,
  SHIGURE.Correction.Effective.generate_constant,
  SHIGURE.Correction.Effective.constant_plans,
  SHIGURE.Correction.Effective.empty_plans,
  SHIGURE.Correction.Effective.insoluble_plans,
  SHIGURE.Ariadne.Selection.actionOnBases,
  SHIGURE.Ariadne.Selection.actionOnBases_apply,
  SHIGURE.Ariadne.Selection.actionOnBases_base,
  SHIGURE.Ariadne.Selection.actionOnBases_eq_iff,
  SHIGURE.Ariadne.Selection.applyCoordinates,
  SHIGURE.Ariadne.Selection.applyCoordinates_edge,
  SHIGURE.Ariadne.Selection.applyCoordinates_eq_iff,
  SHIGURE.Ariadne.Selection.applyCoordinates_fixed,
  SHIGURE.Ariadne.Selection.applyCoordinates_forbidden,
  SHIGURE.Ariadne.Selection.applyCoordinates_injective,
  SHIGURE.Ariadne.InputFamily.repairOfCoordinates,
  SHIGURE.Ariadne.InputFamily.repairOfCoordinates_lift,
  SHIGURE.Ariadne.InputFamily.repairOfCoordinates_op,
  SHIGURE.Ariadne.InputFamily.repairOfCoordinates_eq,
  SHIGURE.Ariadne.InputFamily.repairOfCoordinates_coord,
  SHIGURE.Ariadne.InputFamily.repairOfCoordinates_op_eq_iff,
  SHIGURE.Ariadne.Network.affineColumns,
  SHIGURE.Ariadne.Network.affineColumns_zero,
  SHIGURE.Ariadne.Network.affineColumns_succ,
  SHIGURE.Ariadne.Network.affineColumns_eq,
  SHIGURE.Ariadne.Network.evaluate_columns,
  SHIGURE.Ariadne.Network.affineColumns_injective,
  SHIGURE.Ariadne.Network.affineTable,
  SHIGURE.Ariadne.Network.affineTable_length,
  SHIGURE.Ariadne.Network.affineTable_get,
  SHIGURE.Ariadne.Network.affineTable_origin,
  SHIGURE.Ariadne.Selection.executeAction,
  SHIGURE.Ariadne.Selection.executeAction_of_answer,
  SHIGURE.Ariadne.InputFamily.generated_restores,
  SHIGURE.Query.Enumeration.Decodes.pullback,
  SHIGURE.Correction.coordinateInputs,
  SHIGURE.Correction.coordinateInputs_val,
  SHIGURE.Correction.coordinateInputs_probe,
  SHIGURE.Correction.coordinateDecoder,
  SHIGURE.Correction.coordinateDecoder_decodes,
  SHIGURE.Correction.valid_encode_iff,
  SHIGURE.Correction.coordinate_selects_iff,
  SHIGURE.Correction.solveInCoordinates,
  SHIGURE.Correction.solveInCoordinates_runs,
  SHIGURE.Correction.solveInCoordinates_optimal,
  SHIGURE.Correction.coordinateDual,
  SHIGURE.Correction.solveInCoordinates_dual,
  SHIGURE.Correction.solveInCoordinates_dual_fiber,
  SHIGURE.Ariadne.InputFamily.generated_dual_iff,
  SHIGURE.Correction.inCoordinates,
  SHIGURE.Correction.inCoordinates_D,
  SHIGURE.Correction.inCoordinates_B,
  SHIGURE.Correction.inCoordinates_rhs,
  SHIGURE.Correction.equation_inCoordinates_iff,
  SHIGURE.Correction.coordinateSolutions,
  SHIGURE.Correction.coordinateSolutions_val,
  SHIGURE.Correction.coordinateSolutions_symm_val,
  SHIGURE.Correction.solvable_inCoordinates_iff,
  SHIGURE.Correction.valid_inCoordinates_iff,
  SHIGURE.Correction.valid_decode_iff,
  SHIGURE.Correction.decision_inCoordinates_iff,
  SHIGURE.Correction.direction_inCoordinates_iff,
  SHIGURE.Correction.input_inCoordinates_iff,
  SHIGURE.Correction.dual_inCoordinates,
  SHIGURE.Ariadne.Network.TableExample.quiver,
  SHIGURE.Ariadne.Network.TableExample.cells,
  SHIGURE.Ariadne.Network.TableExample.order,
  SHIGURE.Ariadne.Network.TableExample.data,
  SHIGURE.Ariadne.Network.TableExample.system,
  SHIGURE.Ariadne.Network.TableExample.comparison,
  SHIGURE.Ariadne.Network.TableExample.valid_iff,
  SHIGURE.Ariadne.Network.TableExample.common_correction,
  SHIGURE.Ariadne.Network.TableExample.zero_invalid,
  SHIGURE.Ariadne.Network.TableExample.different_tables,
  SHIGURE.Ariadne.Network.TableExample.no_common_table,
  SHIGURE.Correction.solveInCoordinates_failure,
  SHIGURE.Ariadne.InputFamily.rejected_separates,
  SHIGURE.Ariadne.Network.operationColumns,
  SHIGURE.Ariadne.Network.operationColumns_injective,
  SHIGURE.Ariadne.Network.operationColumns_eq,
  SHIGURE.Ariadne.Network.Primitives.repairOfCoordinates_table,
  SHIGURE.Ariadne.Network.Primitives.repairOfCoordinates_table_iff,
  SHIGURE.Ariadne.Network.Primitives.decodedTranslations,
  SHIGURE.Ariadne.Network.Primitives.decodedTranslations_eq,
  SHIGURE.Ariadne.Network.Primitives.decoded_laws_iff,
  SHIGURE.Ariadne.Network.Primitives.repairOfCoordinates_apply,
  SHIGURE.Correction.realizeAnswer,
  SHIGURE.Correction.realizeAnswer_none_iff,
  SHIGURE.Correction.realizeAnswer_some_iff,
  SHIGURE.Ariadne.InputFamily.restoreOutput,
  SHIGURE.Ariadne.InputFamily.restoreOutput_op,
  SHIGURE.Ariadne.InputFamily.restoreOutput_none_iff,
  SHIGURE.Ariadne.InputFamily.restoreOutput_some_iff,
  SHIGURE.Ariadne.Operations.writeTable,
  SHIGURE.Ariadne.Operations.writeTable_length,
  SHIGURE.Ariadne.Operations.writeTable_get,
  SHIGURE.Ariadne.Operations.writeTable_injective,
  SHIGURE.Ariadne.InputFamily.restoreOutput_table,
  SHIGURE.Ariadne.InputFamily.repairOfCoordinates_table_eq_iff,
  SHIGURE.Ariadne.InputFamily.coordinatePoints,
  SHIGURE.Ariadne.InputFamily.coordinatePoints_value,
  SHIGURE.Ariadne.InputFamily.coordinateRepairs,
  SHIGURE.Ariadne.InputFamily.coordinateRepairs_op,
  SHIGURE.Ariadne.InputFamily.coordinateRepairs_coord,
  SHIGURE.Ariadne.InputFamily.coordinateRepairs_symm_val,
  SHIGURE.Ariadne.InputFamily.coordinate_valid_none_iff,
  SHIGURE.Ariadne.InputFamily.coordinate_valid_some_iff
]

end SHIGURE.AxiomAudit.Part6RepairProcedures

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RepairProcedures
