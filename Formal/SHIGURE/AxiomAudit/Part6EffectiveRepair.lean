import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Effective.Affine
import Formal.SHIGURE.Part6.RepairObservation.Effective.Anchor
import Formal.SHIGURE.Part6.RepairObservation.Effective.Basis
import Formal.SHIGURE.Part6.RepairObservation.Effective.Block
import Formal.SHIGURE.Part6.RepairObservation.Effective.Data
import Formal.SHIGURE.Part6.RepairObservation.Effective.Decision
import Formal.SHIGURE.Part6.RepairObservation.Effective.Directions
import Formal.SHIGURE.Part6.RepairObservation.Effective.Failure
import Formal.SHIGURE.Part6.RepairObservation.Effective.Field
import Formal.SHIGURE.Part6.RepairObservation.Effective.Integer
import Formal.SHIGURE.Part6.RepairObservation.Effective.Known
import Formal.SHIGURE.Part6.RepairObservation.Effective.Observation
import Formal.SHIGURE.Part6.RepairObservation.Effective.Output
import Formal.SHIGURE.Part6.RepairObservation.Effective.Reference
import Formal.SHIGURE.Part6.RepairObservation.Effective.Representative
import Formal.SHIGURE.Part6.RepairObservation.Effective.Rows
import Formal.SHIGURE.Part6.RepairObservation.Effective.Scalar
import Formal.SHIGURE.Part6.RepairObservation.Effective.Selected
import Formal.SHIGURE.Part6.RepairObservation.Effective.Slack
import Formal.SHIGURE.Part6.RepairObservation.Effective.System
import Formal.SHIGURE.Part6.RepairObservation.Effective.Test
import Formal.SHIGURE.Part6.RepairObservation.Effective.Witness
import Formal.SHIGURE.Part6.RepairObservation.Effective.Zero

/-! # Kernel audit for effective correction and obstruction searches -/

namespace SHIGURE.AxiomAudit.Part6EffectiveRepair

/-- Proposition 21.9. An empty input family has a computable dual certificate. -/
theorem check_empty_dual (K : Type) [Field K] [DecidableEq K] :
    ∃ ψ, Correction.Effective.dual (0 : Smith.Mat K 1 1) 1 = some ψ ∧
      ψ.comp (0 : Smith.Mat K 1 1).mulVecLin = 0 ∧ ψ 1 ≠ 0 :=
  Correction.Effective.Zero.empty_dual K

#shigure_assert_standard_axioms_of [
  SHIGURE.Correction.Effective.linearRows,
  SHIGURE.Correction.Effective.known_hidden_iff,
  SHIGURE.Correction.Effective.known_representative_none_iff,
  SHIGURE.Correction.Effective.known_representative_some,
  SHIGURE.Correction.Effective.Data.anchor,
  SHIGURE.Correction.Effective.Data.anchor_none_iff,
  SHIGURE.Correction.Effective.Data.anchor_some,
  SHIGURE.Correction.Effective.Data.anchor_solvable,
  SHIGURE.Correction.Effective.Data.anchor_exists_iff,
  SHIGURE.Correction.Effective.Data.uniform_failure,
  SHIGURE.Correction.Effective.known_basis,
  SHIGURE.Correction.Effective.image_basis,
  SHIGURE.Correction.Effective.difference,
  SHIGURE.Correction.Effective.difference_mulVec,
  SHIGURE.Correction.Effective.difference_append,
  SHIGURE.Correction.Effective.difference_zero_mulVec,
  SHIGURE.Correction.Effective.Data,
  SHIGURE.Correction.Effective.Data.D,
  SHIGURE.Correction.Effective.Data.B,
  SHIGURE.Correction.Effective.Data.b,
  SHIGURE.Correction.Effective.Data.v₀,
  SHIGURE.Correction.Effective.Data.T,
  SHIGURE.Correction.Effective.Rows,
  SHIGURE.Correction.Effective.Rows.A,
  SHIGURE.Correction.Effective.Rows.m,
  SHIGURE.Correction.Effective.Data.E,
  SHIGURE.Correction.Effective.Data.N,
  SHIGURE.Correction.Effective.Data.F,
  SHIGURE.Correction.Effective.Data.point,
  SHIGURE.Correction.Effective.Data.point_eq,
  SHIGURE.Correction.Effective.Data.target,
  SHIGURE.Correction.Effective.Data.target_eq,
  SHIGURE.Correction.Effective.Data.mem_N_iff,
  SHIGURE.Correction.Effective.Data.mem_F_iff,
  SHIGURE.Correction.Effective.Data.point_mem,
  SHIGURE.Correction.Effective.Data.origin_mem,
  SHIGURE.Correction.Effective.Data.decisionFailure,
  SHIGURE.Correction.Effective.Data.decisionFailure_none_iff,
  SHIGURE.Correction.Effective.Data.decisionFailure_some,
  SHIGURE.Correction.Effective.Data.numericalFailure,
  SHIGURE.Correction.Effective.Data.numericalFailure_none_iff,
  SHIGURE.Correction.Effective.Data.numericalFailure_some,
  SHIGURE.Correction.Effective.Data.hidden_iff_lift,
  SHIGURE.Correction.Effective.Data.generators,
  SHIGURE.Correction.Effective.Data.hidden_iff_generated,
  SHIGURE.Correction.Effective.Data.hidden_col,
  SHIGURE.Correction.Effective.Data.anchor_dual,
  SHIGURE.Correction.Effective.Data.actual_dual,
  SHIGURE.Correction.Effective.Data.decisionFailure_iff_quotient,
  SHIGURE.Correction.Effective.known_anchor_none_iff,
  SHIGURE.Correction.Effective.known_anchor_some,
  SHIGURE.Correction.Effective.known_dual,
  SHIGURE.Correction.Effective.Data.correct_dual,
  SHIGURE.Correction.Effective.Data.output_dual,
  SHIGURE.Correction.Effective.Data.representative_dual,
  SHIGURE.Correction.Effective.Integer.data,
  SHIGURE.Correction.Effective.Integer.rows,
  SHIGURE.Correction.Effective.Integer.redundant,
  SHIGURE.Correction.Effective.Integer.direction,
  SHIGURE.Correction.Effective.Integer.observed,
  SHIGURE.Correction.Effective.Integer.image,
  SHIGURE.Correction.Effective.Integer.match_pair,
  SHIGURE.Correction.Effective.Integer.silent_pair,
  SHIGURE.Correction.Effective.Integer.hidden_pair,
  SHIGURE.Correction.Effective.Integer.parity_decision,
  SHIGURE.Correction.Effective.Integer.parity_numerical,
  SHIGURE.Correction.Effective.Integer.exact_numerical,
  SHIGURE.Correction.Effective.Integer.inconsistent,
  SHIGURE.Correction.Effective.Integer.no_question_pair,
  SHIGURE.Correction.Effective.known,
  SHIGURE.Correction.Effective.known_none_iff,
  SHIGURE.Correction.Effective.known_some,
  SHIGURE.Correction.Effective.known_coordinates,
  SHIGURE.Correction.Effective.known_equation,
  SHIGURE.Correction.Effective.Rows.Matches,
  SHIGURE.Correction.Effective.Rows.Silent,
  SHIGURE.Correction.Effective.Rows.matches_self,
  SHIGURE.Correction.Effective.Rows.matches_iff,
  SHIGURE.Correction.Effective.Rows.silent_of_matches,
  SHIGURE.Correction.Effective.Rows.matches_add,
  SHIGURE.Correction.Effective.Rows.matches_exact,
  SHIGURE.Correction.Effective.Data.Hidden,
  SHIGURE.Correction.Effective.Data.hidden_sub,
  SHIGURE.Correction.Effective.Data.add_hidden,
  SHIGURE.Correction.Effective.Data.correct,
  SHIGURE.Correction.Effective.Data.correct_valid,
  SHIGURE.Correction.Effective.Data.output,
  SHIGURE.Correction.Effective.Data.output_eq_bind,
  SHIGURE.Correction.Effective.Data.output_of_inconsistent,
  SHIGURE.Correction.Effective.Data.output_valid,
  SHIGURE.Correction.Effective.Data.output_decision,
  SHIGURE.Correction.Effective.Data.output_numerical,
  SHIGURE.Correction.Effective.Data.joint,
  SHIGURE.Correction.Effective.Data.restore,
  SHIGURE.Correction.Effective.Data.joint_iff,
  SHIGURE.Correction.Effective.Data.joint_exists_iff,
  SHIGURE.Correction.Effective.Data.input_matches,
  SHIGURE.Correction.Effective.Data.values_iff,
  SHIGURE.Correction.Effective.Data.representative,
  SHIGURE.Correction.Effective.Data.representative_none_iff,
  SHIGURE.Correction.Effective.Data.representative_some,
  SHIGURE.Correction.Effective.Data.representative_exists,
  SHIGURE.Correction.Effective.Rows.restrict,
  SHIGURE.Correction.Effective.Rows.matrix,
  SHIGURE.Correction.Effective.Rows.moduli,
  SHIGURE.Correction.Effective.Rows.matrix_mulVec,
  SHIGURE.Correction.Effective.Rows.forall_iff,
  SHIGURE.Correction.Effective.Rows.matches_selected_iff,
  SHIGURE.Correction.Effective.Scalar.data,
  SHIGURE.Correction.Effective.Scalar.rows,
  SHIGURE.Correction.Effective.Scalar.mem,
  SHIGURE.Correction.Effective.Scalar.hidden,
  SHIGURE.Correction.Effective.Scalar.equation,
  SHIGURE.Correction.Effective.Scalar.solvable,
  SHIGURE.Correction.Effective.Scalar.decision_passes,
  SHIGURE.Correction.Effective.Scalar.decision_true,
  SHIGURE.Correction.Effective.Scalar.numerical_fails,
  SHIGURE.Correction.Effective.Scalar.numerical_pair,
  SHIGURE.Correction.Effective.Scalar.readOne,
  SHIGURE.Correction.Effective.Scalar.numerical_passes,
  SHIGURE.Correction.Effective.Scalar.output_exact,
  SHIGURE.Correction.Effective.Scalar.selected_output,
  SHIGURE.Correction.Effective.Rows.pad,
  SHIGURE.Correction.Effective.Rows.pad_mem,
  SHIGURE.Correction.Effective.Data.representative_eq_of,
  SHIGURE.Correction.Effective.Data.output_eq_of,
  SHIGURE.Correction.Effective.Data.onSelected,
  SHIGURE.Correction.Effective.Data.onSelected_eq,
  SHIGURE.Correction.Effective.Rows.slack,
  SHIGURE.Correction.Effective.Rows.moduli_iff,
  SHIGURE.Correction.Effective.Rows.matches_slack_iff,
  SHIGURE.Correction.Effective.Rows.silent_slack_iff,
  SHIGURE.Correction.Effective.Data.system,
  SHIGURE.Correction.Effective.Data.values,
  SHIGURE.Correction.Effective.Data.project,
  SHIGURE.Correction.Effective.Data.input,
  SHIGURE.Correction.Effective.Data.system_mulVec,
  SHIGURE.Correction.Effective.Data.project_mulVec,
  SHIGURE.Correction.Effective.Data.system_iff,
  SHIGURE.Correction.Effective.Data.hidden_le_iff,
  SHIGURE.Correction.Effective.Data.failure,
  SHIGURE.Correction.Effective.Data.failure_none_iff,
  SHIGURE.Correction.Effective.Data.failure_some,
  SHIGURE.Correction.Effective.Data.decisionWitness,
  SHIGURE.Correction.Effective.Data.decisionWitness_some,
  SHIGURE.Correction.Effective.Data.numericalWitness,
  SHIGURE.Correction.Effective.Data.numericalWitness_some,
  SHIGURE.Correction.Effective.Data.decisionWitness_of_results,
  SHIGURE.Correction.Effective.Data.numericalWitness_of_results,
  SHIGURE.Correction.Effective.Zero.empty,
  SHIGURE.Correction.Effective.Zero.empty_dual,
  SHIGURE.Correction.Effective.Zero.uniform,
  SHIGURE.Correction.Effective.Zero.uniform_dual
]

end SHIGURE.AxiomAudit.Part6EffectiveRepair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6EffectiveRepair
