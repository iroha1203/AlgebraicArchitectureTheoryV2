import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationRevision.ArithmeticUpdates
import Formal.SHIGURE.Part6.ObservationRevision.Cokernel
import Formal.SHIGURE.Part6.ObservationRevision.Doubling
import Formal.SHIGURE.Part6.ObservationRevision.DoublingCokernel
import Formal.SHIGURE.Part6.ObservationRevision.DoublingRecords
import Formal.SHIGURE.Part6.ObservationRevision.KernelDecomposition
import Formal.SHIGURE.Part6.ObservationRevision.ObstructionKernel
import Formal.SHIGURE.Part6.ObservationRevision.QuotientSurjection
import Formal.SHIGURE.Part6.ObservationRevision.Recover
import Formal.SHIGURE.Part6.ObservationRevision.RetainedOperator
import Formal.SHIGURE.Part6.ObservationRevision.SmithQuotient
import Formal.SHIGURE.Part6.ObservationRevision.SmithSums

/-! # Kernel audit for reuse of a repair operator (§19.3) -/

namespace SHIGURE.AxiomAudit.Part6RightHandSide

/-- The retained operator has no integral solution at the odd right-hand side. -/
theorem odd_update :
    ¬ ∃ x, Matrix.mulVec Smith.Doubling.twice x = fun _ => 3 :=
  Smith.Doubling.impossible

#shigure_assert_standard_axioms_of [
  SHIGURE.Smith.pid_fibers,
  SHIGURE.Smith.integer_recover,
  SHIGURE.Smith.field_recover,
  SHIGURE.Smith.Form.cokerEquiv,
  SHIGURE.Smith.Form.cokerEquiv_mk,
  SHIGURE.Smith.Form.class_zero,
  SHIGURE.Smith.Doubling.twice,
  SHIGURE.Smith.Doubling.form,
  SHIGURE.Smith.Doubling.fiber,
  SHIGURE.Smith.Doubling.even,
  SHIGURE.Smith.Doubling.update,
  SHIGURE.Smith.Doubling.tests,
  SHIGURE.Smith.Doubling.impossible,
  SHIGURE.Smith.Doubling.residue,
  SHIGURE.Smith.Doubling.ModTwo,
  SHIGURE.Smith.Doubling.single,
  SHIGURE.Smith.Doubling.coker,
  SHIGURE.Smith.Doubling.coker_mk,
  SHIGURE.Observation.DoublingRecords.frame,
  SHIGURE.Observation.DoublingRecords.record,
  SHIGURE.Observation.DoublingRecords.kept,
  SHIGURE.Observation.DoublingRecords.side,
  SHIGURE.Observation.DoublingRecords.span,
  SHIGURE.Observation.DoublingRecords.op,
  SHIGURE.Observation.DoublingRecords.rhs,
  SHIGURE.Observation.DoublingRecords.world,
  SHIGURE.Observation.DoublingRecords.record_iff,
  SHIGURE.Observation.DoublingRecords.realizes,
  SHIGURE.Observation.DoublingRecords.unique,
  SHIGURE.Observation.DoublingRecords.not_fixed,
  SHIGURE.Observation.DoublingRecords.revised,
  SHIGURE.Observation.DoublingRecords.relabel,
  SHIGURE.Smith.Form.kernel_decomposition,
  SHIGURE.Smith.Form.residues_zero,
  SHIGURE.Smith.Form.free_zero,
  SHIGURE.Smith.Form.obstruction_eq_zero,
  SHIGURE.Smith.Form.ker_obstruction,
  SHIGURE.Smith.Form.project_surjective,
  SHIGURE.Smith.Form.obstruction_surjective,
  SHIGURE.Smith.Form.recover,
  SHIGURE.Smith.Form.recover_some_iff,
  SHIGURE.Smith.Form.recover_none_iff,
  SHIGURE.Smith.Form.recover_spec,
  SHIGURE.Observation.Presentation.Span.operator_eq,
  SHIGURE.Observation.Presentation.Span.unchanged,
  SHIGURE.Observation.Presentation.Span.common_coker,
  SHIGURE.Observation.Presentation.Span.all_solutions,
  SHIGURE.Observation.Presentation.Span.recover_at,
  SHIGURE.Observation.Presentation.Span.labels_only,
  SHIGURE.Smith.Coker,
  SHIGURE.Smith.Form.Residue,
  SHIGURE.Smith.Form.Factors,
  SHIGURE.Smith.Form.project,
  SHIGURE.Smith.Form.obstruction,
  SHIGURE.Smith.Form.project_fst,
  SHIGURE.Smith.Form.project_snd,
  SHIGURE.Smith.Form.obstruction_apply,
  SHIGURE.Smith.Form.kernel_sum,
  SHIGURE.Smith.Form.cokerSum,
  SHIGURE.Smith.Form.cokerSum_mk
]

end SHIGURE.AxiomAudit.Part6RightHandSide

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RightHandSide
