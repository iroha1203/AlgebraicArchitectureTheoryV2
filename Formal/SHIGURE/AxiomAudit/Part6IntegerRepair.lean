import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Comparison
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Costs
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Data
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Examples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Group
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Hidden
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Instances
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Network
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Observed
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Outputs
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Counterexamples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Examples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Hidden
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Kernel
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Modular
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Reply
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Representative
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Rows
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Columns
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Components
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Decoders
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Examples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.FreeRows
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Input
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Minimum
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Negative
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Stored
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Tables
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Uniform
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.ZeroMatrix

/-! # Kernel audit for affine integer inputs and compiled repair procedures -/

namespace SHIGURE.AxiomAudit.Part6IntegerRepair

open Correction.Effective.Integer

/-- Example 21.26. The parity equation and the zero matrix have different free tests. -/
theorem check_free :
    data.freeVanishes = true ∧ zeroSystem.freeVanishes = false :=
  free_test_pair

#shigure_assert_standard_axioms_of [
  SHIGURE.Correction.Effective.Data.integral,
  SHIGURE.Correction.Effective.Data.integral_E,
  SHIGURE.Correction.Effective.Data.integral_N,
  SHIGURE.Correction.Effective.Data.integral_F,
  SHIGURE.Correction.Effective.Data.observed_ask,
  SHIGURE.Correction.Effective.Data.decisionFailure_iff_selects,
  SHIGURE.Correction.Effective.Data.numericalFailure_iff_selects,
  SHIGURE.Correction.Integral.Data.decision_cost,
  SHIGURE.Correction.Integral.Data.numerical_cost,
  SHIGURE.Correction.Integral.Data.decision_cost_top,
  SHIGURE.Correction.Integral.Data.numerical_cost_top,
  SHIGURE.Correction.Integral.Data.decision_attained,
  SHIGURE.Correction.Integral.Data.numerical_attained,
  SHIGURE.Correction.Integral.Data.impossible_costs,
  SHIGURE.Correction.Integral.Data,
  SHIGURE.Correction.Integral.Data.D,
  SHIGURE.Correction.Integral.Data.B,
  SHIGURE.Correction.Integral.Data.b,
  SHIGURE.Correction.Integral.Data.v₀,
  SHIGURE.Correction.Integral.Data.N,
  SHIGURE.Correction.Integral.Data.E,
  SHIGURE.Correction.Integral.Data.F,
  SHIGURE.Correction.Integral.Data.mem_F_iff,
  SHIGURE.Correction.Integral.Data.origin_mem,
  SHIGURE.Correction.Integral.Data.shape,
  SHIGURE.Correction.Integral.Data.rhs_eq,
  SHIGURE.Correction.Integral.Data.solvable_iff,
  SHIGURE.Correction.Integral.Data.valid_some_iff,
  SHIGURE.Correction.Integral.Data.valid_none_iff,
  SHIGURE.Correction.Integral.Examples.feasible,
  SHIGURE.Correction.Integral.Examples.decision_pair,
  SHIGURE.Correction.Integral.Examples.numerical_pair,
  SHIGURE.Correction.Integral.Examples.twice_free,
  SHIGURE.Correction.Integral.Examples.offset,
  SHIGURE.Correction.Integral.Examples.compiled_iff,
  SHIGURE.Correction.Integral.Examples.compiled_pair,
  SHIGURE.Correction.Integral.Examples.odd,
  SHIGURE.Correction.Integral.Examples.odd_impossible,
  SHIGURE.Correction.Integral.Examples.odd_inputs,
  SHIGURE.Correction.Integral.Examples.odd_kernel_failure,
  SHIGURE.Correction.Integral.Examples.odd_costs,
  SHIGURE.Correction.Integral.Examples.permitted_pair,
  SHIGURE.Correction.Integral.Data.image_le_iff,
  SHIGURE.Correction.Integral.Data.decision_iff,
  SHIGURE.Correction.Integral.Data.numerical_iff,
  SHIGURE.Correction.Integral.Data.hidden_pair,
  SHIGURE.Correction.Integral.Data.decision_iff_rows,
  SHIGURE.Correction.Integral.Data.residueRows,
  SHIGURE.Correction.Integral.Data.residueRows_positive,
  SHIGURE.Correction.Integral.Data.residueRows_ask,
  SHIGURE.Correction.Integral.Data.residue_image,
  SHIGURE.Correction.Integral.Data.residueAnswer,
  SHIGURE.Correction.Integral.Data.residueAnswer_valid,
  SHIGURE.Correction.Integral.Data.residue_selects,
  SHIGURE.Correction.Effective.Data.residueRows_decisionFailure,
  SHIGURE.Correction.Integral.edgeMatrix,
  SHIGURE.Correction.Integral.edge_matrix_apply,
  SHIGURE.Correction.Integral.permitted,
  SHIGURE.Correction.Integral.zero_off_permitted_iff,
  SHIGURE.Correction.Integral.knownDirections,
  SHIGURE.Correction.Integral.known_iff,
  SHIGURE.Correction.Integral.input_laws,
  SHIGURE.Correction.Integral.exists_system,
  SHIGURE.Correction.Integral.system,
  SHIGURE.Correction.Integral.mem_system,
  SHIGURE.Correction.Integral.system_D,
  SHIGURE.Correction.Integral.system_B,
  SHIGURE.Correction.Integral.system_rhs,
  SHIGURE.Correction.Integral.restore_edge,
  SHIGURE.Correction.Integral.recover_values,
  SHIGURE.Correction.Integral.valid_iff_laws,
  SHIGURE.Correction.Integral.failure_iff_no_repair,
  SHIGURE.Correction.Integral.readings,
  SHIGURE.Correction.Integral.readings_apply,
  SHIGURE.Correction.Integral.mem_readings_ker,
  SHIGURE.Correction.Integral.readings_eq_observe,
  SHIGURE.Correction.Effective.Rows.observe_eq_readings,
  SHIGURE.Correction.Effective.Rows.exact_iff,
  SHIGURE.Correction.Effective.Rows.residue_iff,
  SHIGURE.Correction.Integral.coordinates,
  SHIGURE.Correction.Integral.coordinates_apply,
  SHIGURE.Correction.Integral.coordinates_injective,
  SHIGURE.Correction.Integral.decode,
  SHIGURE.Correction.Integral.decode_mem,
  SHIGURE.Correction.Integral.decode_of_notMem,
  SHIGURE.Correction.Integral.coordinates_decode,
  SHIGURE.Correction.Integral.existsUnique_decode_iff,
  SHIGURE.Correction.Effective.Data.decisionWitness_observe,
  SHIGURE.Correction.Effective.Data.numericalWitness_observe,
  SHIGURE.Correction.Effective.Data.decisionWitness_exists,
  SHIGURE.Correction.Effective.Data.numericalWitness_exists,
  SHIGURE.Correction.Effective.Integer.negative_value,
  SHIGURE.Correction.Effective.Integer.shared_parity,
  SHIGURE.Correction.Effective.Integer.parity_output,
  SHIGURE.Correction.Effective.Integer.exact_output,
  SHIGURE.Correction.Effective.Integer.parity_pair,
  SHIGURE.Correction.Effective.Rows.observe_zero_iff,
  SHIGURE.Correction.Effective.Rows.observe_iff_matches,
  SHIGURE.Correction.Effective.Data.hidden_iff_ker,
  SHIGURE.Correction.Effective.Data.observe_iff_hidden,
  SHIGURE.Correction.Effective.Data.range_generators,
  SHIGURE.Correction.Effective.Data.decisionFailure_iff_observe,
  SHIGURE.Correction.Effective.Data.numericalFailure_iff_observe,
  SHIGURE.Correction.Effective.Rows.ask_cast_iff,
  SHIGURE.Correction.Effective.Rows.ask_zero_iff,
  SHIGURE.Correction.Effective.Rows.liftAnswer,
  SHIGURE.Correction.Effective.Rows.cast_liftAnswer,
  SHIGURE.Correction.Effective.Rows.ask_eq_iff,
  SHIGURE.Correction.Effective.Rows.lift_exact,
  SHIGURE.Correction.Effective.Rows.finiteAnswer,
  SHIGURE.Correction.Effective.Rows.lift_residue,
  SHIGURE.Correction.Effective.Rows.decode,
  SHIGURE.Correction.Effective.Rows.selected,
  SHIGURE.Correction.Effective.Rows.matches_decode_iff,
  SHIGURE.Correction.Effective.Rows.matches_selected_iff_observe,
  SHIGURE.Correction.Effective.Rows.matches_reply,
  SHIGURE.Correction.Effective.Rows.matches_all_iff,
  SHIGURE.Correction.Effective.Rows.liftReplies,
  SHIGURE.Correction.Effective.Rows.matches_liftReplies_iff,
  SHIGURE.Correction.Effective.Data.output_liftReplies_eq,
  SHIGURE.Correction.Effective.Data.representative_lift_none_iff,
  SHIGURE.Correction.Effective.Data.representative_lift_some,
  SHIGURE.Correction.Effective.Data.output_decision_observe,
  SHIGURE.Correction.Effective.Data.output_numerical_observe,
  SHIGURE.Correction.Effective.Rows.Answer,
  SHIGURE.Correction.Effective.Rows.ask,
  SHIGURE.Correction.Effective.Rows.ask_apply,
  SHIGURE.Correction.Effective.Rows.observe,
  SHIGURE.Correction.Effective.Rows.observe_apply,
  SHIGURE.Correction.Effective.Rows.observe_eq_iff,
  SHIGURE.Correction.Effective.Rows.observe_univ_iff,
  SHIGURE.Correction.Effective.Data.solveStored,
  SHIGURE.Correction.Effective.Data.solveStored_eq,
  SHIGURE.Correction.Effective.Data.scanColumns,
  SHIGURE.Correction.Effective.Data.scanColumns_eq,
  SHIGURE.Correction.Effective.Data.decisionFailure_iff_rows,
  SHIGURE.Correction.Effective.Data.integerDecision_reject_iff,
  SHIGURE.Correction.Effective.Data.integerDecision_iff_obstruction,
  SHIGURE.Correction.Effective.Data.integerDecision,
  SHIGURE.Correction.Effective.Data.integerDecision_eq,
  SHIGURE.Correction.Effective.Data.integerNumerical,
  SHIGURE.Correction.Effective.Data.integerNumerical_eq,
  SHIGURE.Correction.Effective.Data.integer_decision,
  SHIGURE.Correction.Effective.Data.integer_numerical,
  SHIGURE.Correction.Effective.Integer.parity_decoder,
  SHIGURE.Correction.Effective.Integer.concrete_decoder,
  SHIGURE.Correction.Effective.Integer.free_test_pair,
  SHIGURE.Correction.Effective.Data.freeVanishes,
  SHIGURE.Correction.Effective.Data.freeVanishes_iff,
  SHIGURE.Correction.Effective.Data.freeVanishes_iff_all,
  SHIGURE.Correction.Effective.Data.freeVanishes_decision,
  SHIGURE.Correction.Effective.prepareInteger,
  SHIGURE.Correction.Effective.prepareInteger_none,
  SHIGURE.Correction.Effective.prepareInteger_some,
  SHIGURE.Correction.Effective.prepareInteger_no_anchor,
  SHIGURE.Correction.Effective.prepareInteger_empty_costs,
  SHIGURE.Correction.Effective.Data.solveIntegerDecision_optimal,
  SHIGURE.Correction.Effective.Data.solveIntegerNumerical_optimal,
  SHIGURE.Correction.Effective.Data.solveIntegerDecision_negative,
  SHIGURE.Correction.Effective.Data.solveIntegerNumerical_negative,
  SHIGURE.Correction.Effective.Data.decisionColumn,
  SHIGURE.Correction.Effective.Data.decisionColumn_eq,
  SHIGURE.Correction.Effective.Data.numericalColumn,
  SHIGURE.Correction.Effective.Data.numericalColumn_eq,
  SHIGURE.Correction.Effective.Data.integerOutput,
  SHIGURE.Correction.Effective.Data.integerOutput_eq,
  SHIGURE.Correction.Effective.Data.integerDecisionPair,
  SHIGURE.Correction.Effective.Data.integerDecisionPair_eq,
  SHIGURE.Correction.Effective.Data.integerNumericalPair,
  SHIGURE.Correction.Effective.Data.integerNumericalPair_eq,
  SHIGURE.Correction.Effective.Data.solveIntegerDecision,
  SHIGURE.Correction.Effective.Data.solveIntegerNumerical,
  SHIGURE.Correction.Effective.Data.solveIntegerDecision_runs,
  SHIGURE.Correction.Effective.Data.solveIntegerNumerical_runs,
  SHIGURE.Correction.Effective.Data.no_anchor_programs,
  SHIGURE.Correction.Effective.Integer.zeroSystem,
  SHIGURE.Correction.Effective.Integer.zeroSystem_iff,
  SHIGURE.Correction.Effective.Integer.no_residue_scan,
  SHIGURE.Correction.Effective.Integer.zeroSystem_free
]

end SHIGURE.AxiomAudit.Part6IntegerRepair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6IntegerRepair
