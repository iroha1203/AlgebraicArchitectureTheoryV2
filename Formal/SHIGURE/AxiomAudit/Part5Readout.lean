import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Operations.Actual
import Formal.SHIGURE.Part5.Operations.ActualClass
import Formal.SHIGURE.Part5.Operations.Graph
import Formal.SHIGURE.Part5.Operations.GraphTest
import Formal.SHIGURE.Part5.Operations.GraphWeight
import Formal.SHIGURE.Part5.Operations.Mismatch
import Formal.SHIGURE.Part5.Operations.ReadClass
import Formal.SHIGURE.Part5.Operations.ReadComplex
import Formal.SHIGURE.Part5.Operations.ReadCorrection
import Formal.SHIGURE.Part5.Operations.ReadInduced
import Formal.SHIGURE.Part5.Operations.ReadMap
import Formal.SHIGURE.Part5.Operations.ReadTarget
import Formal.SHIGURE.Part5.Operations.ReadTest
import Formal.SHIGURE.Part5.Operations.ReadVisible

/-! # 構成16.12 の遷移と診断類の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Readout

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Operation.diff,
  SHIGURE.Diagnostic.Operation.diff_apply,
  SHIGURE.Diagnostic.Operation.actualShort,
  SHIGURE.Diagnostic.Operation.actual,
  SHIGURE.Diagnostic.Operation.actual_d_zero,
  SHIGURE.Diagnostic.Operation.actual_d_one,
  SHIGURE.Diagnostic.Operation.closed,
  SHIGURE.Diagnostic.Operation.edgeClass,
  SHIGURE.Diagnostic.Operation.edgeClass_zero_iff,
  SHIGURE.Diagnostic.Operation.toEdgeClass,
  SHIGURE.Diagnostic.Operation.toEdgeClass_apply,
  SHIGURE.Diagnostic.Operation.toEdgeClass_surjective,
  SHIGURE.Diagnostic.Operation.obstruction_add,
  SHIGURE.Diagnostic.Operation.mismatch_changeOrigin,
  SHIGURE.Diagnostic.Operation.obstruction_changeOrigin,
  SHIGURE.Diagnostic.Operation.diff_eq_mismatch_iff,
  SHIGURE.Diagnostic.Operation.obstruction_zero_iff,
  SHIGURE.Diagnostic.Operation.ends,
  SHIGURE.Diagnostic.Operation.Simple,
  SHIGURE.Diagnostic.Operation.graph,
  SHIGURE.Diagnostic.Operation.adj_iff,
  SHIGURE.Diagnostic.Operation.adjacent,
  SHIGURE.Diagnostic.Operation.triangle_simple,
  SHIGURE.Diagnostic.Operation.triangle_last,
  SHIGURE.Diagnostic.Operation.loop_not_simple,
  SHIGURE.Diagnostic.Operation.exists_edge_of_adj,
  SHIGURE.Diagnostic.Operation.weight,
  SHIGURE.Diagnostic.Operation.weight_forward,
  SHIGURE.Diagnostic.Operation.weight_reverse,
  SHIGURE.Diagnostic.Operation.weight_of_not_adj,
  SHIGURE.Diagnostic.Operation.weight_swap,
  SHIGURE.Diagnostic.Operation.transition,
  SHIGURE.Diagnostic.Operation.transition_forward,
  SHIGURE.Diagnostic.Operation.transition_reverse,
  SHIGURE.Diagnostic.Operation.mismatch,
  SHIGURE.Diagnostic.Operation.mismatch_coord,
  SHIGURE.Diagnostic.Operation.mismatch_apply,
  SHIGURE.Diagnostic.Operation.obstruction,
  SHIGURE.Diagnostic.Operation.obstruction_eq_edgeClass,
  SHIGURE.Diagnostic.Operation.mismatch_add,
  SHIGURE.Diagnostic.Operation.sameQuotient,
  SHIGURE.Diagnostic.Operation.sameQuotient_apply,
  SHIGURE.Diagnostic.Operation.raisedClosed,
  SHIGURE.Diagnostic.Operation.raisedClass,
  SHIGURE.Diagnostic.Operation.raisedClass_surjective,
  SHIGURE.Diagnostic.Operation.raisedClass_zero,
  SHIGURE.Diagnostic.Operation.raisedDiff,
  SHIGURE.Diagnostic.Operation.raised,
  SHIGURE.Diagnostic.Operation.integralView,
  SHIGURE.Diagnostic.Operation.raised_d_zero,
  SHIGURE.Diagnostic.Operation.raised_d_one,
  SHIGURE.Diagnostic.Operation.integralView_d_zero,
  SHIGURE.Diagnostic.Operation.integralView_d_one,
  SHIGURE.Diagnostic.Operation.read_mismatch_add,
  SHIGURE.Diagnostic.Operation.repair_read,
  SHIGURE.Diagnostic.Operation.diag_zero_iff,
  SHIGURE.Diagnostic.Operation.toEdgeClass_zero_iff,
  SHIGURE.Diagnostic.Operation.actualEquiv,
  SHIGURE.Diagnostic.Operation.actualEquiv_apply,
  SHIGURE.Diagnostic.Operation.induced,
  SHIGURE.Diagnostic.Operation.induced_apply,
  SHIGURE.Diagnostic.Operation.diag,
  SHIGURE.Diagnostic.Operation.diag_eq_visibleClass,
  SHIGURE.Diagnostic.Operation.diag_eq,
  SHIGURE.Diagnostic.Operation.diag_add,
  SHIGURE.Diagnostic.Operation.diag_changeOrigin,
  SHIGURE.Diagnostic.Operation.readShort,
  SHIGURE.Diagnostic.Operation.F,
  SHIGURE.Diagnostic.Operation.F_zero,
  SHIGURE.Diagnostic.Operation.F_one,
  SHIGURE.Diagnostic.Operation.F_two,
  SHIGURE.Diagnostic.Operation.visibleClass,
  SHIGURE.Diagnostic.Operation.visibleClass_surjective,
  SHIGURE.Diagnostic.Operation.visibleClass_zero,
  SHIGURE.Diagnostic.Operation.integralClosed,
  SHIGURE.Diagnostic.Operation.integralClass,
  SHIGURE.Diagnostic.Operation.integralClass_surjective,
  SHIGURE.Diagnostic.Operation.integralClass_zero,
  SHIGURE.Diagnostic.Operation.diagnosticEquiv,
  SHIGURE.Diagnostic.Operation.diagnosticEquiv_apply,
  SHIGURE.Diagnostic.Operation.Circuit.noneRelated,
  SHIGURE.Diagnostic.Operation.Circuit.preserves,
  SHIGURE.Diagnostic.Operation.Circuit.complete,
  SHIGURE.Diagnostic.Operation.Circuit.pulse,
  SHIGURE.Diagnostic.Operation.Circuit.mismatch_zero,
  SHIGURE.Diagnostic.Operation.Circuit.read_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.induced_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.diag_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.obstruction_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.diag_zero,
  SHIGURE.Diagnostic.Operation.readVertex,
  SHIGURE.Diagnostic.Operation.readEdge,
  SHIGURE.Diagnostic.Operation.readVertex_apply,
  SHIGURE.Diagnostic.Operation.readEdge_apply,
  SHIGURE.Diagnostic.Operation.read_diff,
  SHIGURE.Diagnostic.Operation.diagnostic_closed
]

end SHIGURE.AxiomAudit.Part5Readout

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Readout
