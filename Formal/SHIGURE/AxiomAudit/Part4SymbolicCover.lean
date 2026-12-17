import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverChart
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverCompare
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverConstant
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverFamily
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverFunctor
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverGlobal
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverGroupoid
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverInverse
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverMap
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverObjects
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverOperation
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverPlan
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverRead
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverReconstruct
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverScope
import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverValues

/-! # Kernel audit for evaluation over a whole cover in Theorem 11.11 -/

namespace SHIGURE.AxiomAudit.Part4SymbolicCover

/-- The Section 11.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Symbolic.chart,
  SHIGURE.Ariadne.Symbolic.localEval,
  SHIGURE.Ariadne.Symbolic.localRecord,
  SHIGURE.Ariadne.Symbolic.value_eval,
  SHIGURE.Ariadne.Symbolic.value_record,
  SHIGURE.Ariadne.Symbolic.sectionAt,
  SHIGURE.Ariadne.Symbolic.toActual,
  SHIGURE.Ariadne.Symbolic.fromActual,
  SHIGURE.Ariadne.Symbolic.from_to,
  SHIGURE.Ariadne.Symbolic.to_from,
  SHIGURE.Ariadne.Symbolic.constant,
  SHIGURE.Ariadne.Symbolic.constant_eq,
  SHIGURE.Ariadne.Symbolic.constantPoint,
  SHIGURE.Ariadne.Symbolic.constant_value,
  SHIGURE.Ariadne.Symbolic.Family,
  SHIGURE.Ariadne.Symbolic.Comparison,
  SHIGURE.Ariadne.Symbolic.Comparison.ext,
  SHIGURE.Ariadne.Symbolic.specialize,
  SHIGURE.Ariadne.Symbolic.archive,
  SHIGURE.Ariadne.Symbolic.archive_specialize,
  SHIGURE.Ariadne.Symbolic.encode,
  SHIGURE.Ariadne.Symbolic.decode,
  SHIGURE.Ariadne.Symbolic.encode_decode,
  SHIGURE.Ariadne.Symbolic.decode_encode,
  SHIGURE.Ariadne.Symbolic.repair_iff,
  SHIGURE.Ariadne.Symbolic.Family.groupoid,
  SHIGURE.Ariadne.Symbolic.Comparison.id_part,
  SHIGURE.Ariadne.Symbolic.Comparison.comp_part,
  SHIGURE.Ariadne.Symbolic.Comparison.transport_label,
  SHIGURE.Ariadne.Symbolic.vertex_ext,
  SHIGURE.Ariadne.Symbolic.vertex_comp,
  SHIGURE.Ariadne.Symbolic.specialize_archive,
  SHIGURE.Ariadne.Symbolic.vertex_eval,
  SHIGURE.Ariadne.Symbolic.vertex_record,
  SHIGURE.Ariadne.Symbolic.evalMap,
  SHIGURE.Ariadne.Symbolic.recordMap,
  SHIGURE.Ariadne.Symbolic.evalObj,
  SHIGURE.Ariadne.Symbolic.recordObj,
  SHIGURE.Ariadne.Symbolic.eval_recordObj,
  SHIGURE.Ariadne.Symbolic.record_evalObj,
  SHIGURE.Ariadne.Symbolic.operation_eq,
  SHIGURE.Ariadne.Symbolic.same_operation,
  SHIGURE.Ariadne.Symbolic.Plan,
  SHIGURE.Ariadne.Symbolic.Plan.Obj,
  SHIGURE.Ariadne.Symbolic.Plan.value,
  SHIGURE.Ariadne.Symbolic.Plan.vertex,
  SHIGURE.Ariadne.Symbolic.decode_operation,
  SHIGURE.Ariadne.Symbolic.decode_candidate,
  SHIGURE.Ariadne.Symbolic.decode_vertex,
  SHIGURE.Ariadne.Symbolic.chart_pair,
  SHIGURE.Ariadne.Symbolic.correction,
  SHIGURE.Ariadne.Symbolic.correction_eq,
  SHIGURE.Ariadne.Symbolic.widen,
  SHIGURE.Ariadne.Symbolic.specialize_widen,
  SHIGURE.Ariadne.Symbolic.decode_widen,
  SHIGURE.Ariadne.Symbolic.encode_widen,
  SHIGURE.Ariadne.Symbolic.public_to,
  SHIGURE.Ariadne.Symbolic.public_from,
  SHIGURE.Ariadne.Symbolic.private_to,
  SHIGURE.Ariadne.Symbolic.recover_to,
  SHIGURE.Ariadne.Symbolic.label_to,
  SHIGURE.Ariadne.Symbolic.label_from
]

end SHIGURE.AxiomAudit.Part4SymbolicCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SymbolicCover
