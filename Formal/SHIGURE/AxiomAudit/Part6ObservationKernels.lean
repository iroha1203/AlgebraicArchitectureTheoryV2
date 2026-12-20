import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts
import Formal.SHIGURE.Part6.RepairObservation.Linear.Dual
import Formal.SHIGURE.Part6.RepairObservation.Linear.Fiber
import Formal.SHIGURE.Part6.RepairObservation.Linear.Kernel
import Formal.SHIGURE.Part6.RepairObservation.Linear.Output
import Formal.SHIGURE.Part6.RepairObservation.Linear.Questions
import Formal.SHIGURE.Part6.RepairObservation.Linear.Rank
import Formal.SHIGURE.Part6.RepairObservation.Linear.Rows
import Formal.SHIGURE.Part6.RepairObservation.Linear.Static
import Formal.SHIGURE.Part6.RepairObservation.Readings.Frozen
import Formal.SHIGURE.Part6.RepairObservation.Readings.Ledger
import Formal.SHIGURE.Part6.RepairObservation.Readings.Local
import Formal.SHIGURE.Part6.RepairObservation.Readings.Permission
import Formal.SHIGURE.Part6.RepairObservation.Readings.Probes
import Formal.SHIGURE.Part6.RepairObservation.Readings.Reference

/-! # Kernel audit for the two observation tests and optimal query counts -/

namespace SHIGURE.AxiomAudit.Part6ObservationKernels

/-- Theorem 21.4. A common numerical answer must preserve the right hand side. -/
theorem check_numerical {k V H Y I : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
    [AddCommGroup I] [Module k I] (E : Correction k V H Y)
    {F : Set V} {N : Submodule k V}
    (shape : ∀ x : F, ∀ v : V, v ∈ F ↔ v - x.val ∈ N) (O : V →ₗ[k] I)
    {x : F} (sol : E.Solvable x.val) :
    Query.Selects (fun v : F => O v.val) (fun v => E.Valid v.val) ↔
      N ⊓ O.ker ≤ E.B.ker :=
  E.numerical_kernel shape O sol

#shigure_assert_standard_axioms_of [
  SHIGURE.Correction.decides_iff,
  SHIGURE.Correction.corrects_iff,
  SHIGURE.Correction.decision_count,
  SHIGURE.Correction.numerical_count,
  SHIGURE.Correction.decision_procedure,
  SHIGURE.Correction.numerical_procedure,
  SHIGURE.Correction.decision_top,
  SHIGURE.Correction.numerical_top,
  SHIGURE.Correction.impossible_counts,
  SHIGURE.Correction.empty_counts,
  SHIGURE.Correction.measurement_ker,
  SHIGURE.Correction.annihilator_measurement,
  SHIGURE.Correction.restricted_ker,
  SHIGURE.Correction.kernel_iff_span,
  SHIGURE.Correction.kernel_iff_rows,
  SHIGURE.Correction.decision_rows,
  SHIGURE.Correction.numerical_rows,
  SHIGURE.Correction.decision_iff,
  SHIGURE.Correction.decision_factor,
  SHIGURE.Correction.decision_of_numerical,
  SHIGURE.Correction.numerical_iff,
  SHIGURE.Correction.constant_impossible,
  SHIGURE.Correction.known,
  SHIGURE.Correction.translate,
  SHIGURE.Correction.difference_mem,
  SHIGURE.Correction.shift,
  SHIGURE.Correction.decision_lower,
  SHIGURE.Correction.numerical_lower,
  SHIGURE.Correction.decision_upper,
  SHIGURE.Correction.numerical_upper,
  SHIGURE.Correction.decision_kernel,
  SHIGURE.Correction.numerical_kernel,
  SHIGURE.Correction.Decision,
  SHIGURE.Correction.decide_true,
  SHIGURE.Correction.decide_false,
  SHIGURE.Correction.Valid,
  SHIGURE.Correction.valid_some,
  SHIGURE.Correction.valid_none,
  SHIGURE.Correction.valid_none_iff_notMem,
  SHIGURE.Correction.exists_valid,
  SHIGURE.Correction.decision_of_valid,
  SHIGURE.Correction.rhs_eq_of_valid,
  SHIGURE.Correction.valid_congr,
  SHIGURE.Correction.ask,
  SHIGURE.Correction.measurement,
  SHIGURE.Correction.measurement_apply,
  SHIGURE.Correction.measurement_zero,
  SHIGURE.Correction.ker_anti,
  SHIGURE.Correction.covers,
  SHIGURE.Correction.covers_iff,
  SHIGURE.Correction.covers_mono,
  SHIGURE.Correction.rank_le_card,
  SHIGURE.Correction.rank_le_minCount,
  SHIGURE.Correction.exists_rank_cover,
  SHIGURE.Correction.minCount_dual,
  SHIGURE.Correction.minCount_dual_top,
  SHIGURE.Correction.scalar,
  SHIGURE.Correction.selected_mulVec,
  SHIGURE.Correction.stack_ker,
  SHIGURE.Correction.stack_rows,
  SHIGURE.Correction.matrix_iff_rows,
  SHIGURE.Correction.staticCount_constant,
  SHIGURE.Correction.decision_staticCount,
  SHIGURE.Correction.numerical_staticCount,
  SHIGURE.Ariadne.Network.Readings.frozen_valid,
  SHIGURE.Ariadne.Network.Readings.frozen_equiv,
  SHIGURE.Ariadne.Network.Readings.repairable,
  SHIGURE.Ariadne.Network.Readings.difference_kernel,
  SHIGURE.Ariadne.Network.Readings.differenceQuotient,
  SHIGURE.Ariadne.Network.Readings.differenceQuotient_apply,
  SHIGURE.Ariadne.Network.Readings.difference_works,
  SHIGURE.Ariadne.Network.Readings.common_impossible,
  SHIGURE.Ariadne.Network.Readings.frozen_decision,
  SHIGURE.Ariadne.Network.Readings.frozen_numerical,
  SHIGURE.Ariadne.Network.Readings.decision_pair,
  SHIGURE.Ariadne.Network.Readings.failure_pair,
  SHIGURE.Ariadne.Network.Readings.covers_pair,
  SHIGURE.Ariadne.Network.Readings.selection_pair,
  SHIGURE.Correction.Compact.candidate,
  SHIGURE.Correction.Compact.adjust,
  SHIGURE.Correction.Compact.adjusted,
  SHIGURE.Correction.Compact.reply,
  SHIGURE.Correction.Compact.balance,
  SHIGURE.Correction.Compact.system,
  SHIGURE.Correction.Compact.valid,
  SHIGURE.Correction.Compact.conserves,
  SHIGURE.Correction.Compact.repaired,
  SHIGURE.Correction.Compact.rejected,
  SHIGURE.Ariadne.Network.Readings.local_equations,
  SHIGURE.Ariadne.Network.Readings.local_decisions,
  SHIGURE.Ariadne.Network.Readings.first_numbers,
  SHIGURE.Ariadne.Network.Readings.second_numbers,
  SHIGURE.Ariadne.Network.Readings.simultaneous,
  SHIGURE.Ariadne.Network.Readings.restored,
  SHIGURE.Ariadne.Network.Readings.enlarged,
  SHIGURE.Ariadne.Network.Readings.enlarged_apply,
  SHIGURE.Ariadne.Network.Readings.enlarged_rhs,
  SHIGURE.Ariadne.Network.Readings.enlarged_onto,
  SHIGURE.Ariadne.Network.Readings.reply,
  SHIGURE.Ariadne.Network.Readings.all_inputs,
  SHIGURE.Ariadne.Network.Readings.enlarged_valid,
  SHIGURE.Ariadne.Network.Readings.enlarged_equiv,
  SHIGURE.Ariadne.Network.Readings.concrete,
  SHIGURE.Ariadne.Network.Readings.enlarged_decision,
  SHIGURE.Ariadne.Network.Readings.enlarged_numerical,
  SHIGURE.Ariadne.Network.Readings.known_kernel,
  SHIGURE.Ariadne.Network.Readings.known_numerical,
  SHIGURE.Ariadne.Network.Readings.query,
  SHIGURE.Ariadne.Network.Readings.first,
  SHIGURE.Ariadne.Network.Readings.second,
  SHIGURE.Ariadne.Network.Readings.difference,
  SHIGURE.Ariadne.Network.Readings.whole,
  SHIGURE.Ariadne.Network.Readings.two_cover,
  SHIGURE.Ariadne.Network.Readings.two_needed,
  SHIGURE.Ariadne.Network.Readings.right_hand_side_count,
  SHIGURE.Correction.Compact.question,
  SHIGURE.Correction.Compact.question_apply,
  SHIGURE.Correction.Compact.soluble,
  SHIGURE.Correction.Compact.obstruction_zero,
  SHIGURE.Correction.Compact.decision_count,
  SHIGURE.Correction.Compact.expression,
  SHIGURE.Correction.Compact.evaluate,
  SHIGURE.Correction.Compact.expression_count,
  SHIGURE.Correction.Compact.actual,
  SHIGURE.Correction.Compact.procedure,
  SHIGURE.Correction.Compact.run,
  SHIGURE.Correction.Compact.numerical_count
]

end SHIGURE.AxiomAudit.Part6ObservationKernels

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6ObservationKernels
