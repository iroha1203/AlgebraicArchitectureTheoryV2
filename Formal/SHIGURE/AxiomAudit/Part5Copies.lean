import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.CopyBetti
import Formal.SHIGURE.Part5.Geometry.CopyDimension
import Formal.SHIGURE.Part5.Geometry.CopyExistence
import Formal.SHIGURE.Part5.Geometry.CopyFamily
import Formal.SHIGURE.Part5.Geometry.CopyFiber
import Formal.SHIGURE.Part5.Geometry.CopyHomology
import Formal.SHIGURE.Part5.Geometry.CopyRealization
import Formal.SHIGURE.Part5.Geometry.CopyStrata
import Formal.SHIGURE.Part5.Geometry.CopyTerms
import Formal.SHIGURE.Part5.Geometry.CopyTest

/-! # 定理D.3 の有限直和による診断次元の実現の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Copies

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Copies.pieces,
  SHIGURE.Diagnostic.Copies.pieces_mono,
  SHIGURE.Diagnostic.Copies.coefficients,
  SHIGURE.Diagnostic.Copies.sumFiber,
  SHIGURE.Diagnostic.Copies.finrank_sumFiber,
  SHIGURE.Diagnostic.Copies.fiberEquiv,
  SHIGURE.Diagnostic.Copies.finrank_fiber,
  SHIGURE.Diagnostic.Copies.exists_realization,
  SHIGURE.Diagnostic.Copies.finrank_realizationFiber_zero,
  SHIGURE.Diagnostic.Copies.cells,
  SHIGURE.Diagnostic.Copies.support,
  SHIGURE.Diagnostic.Copies.mono,
  SHIGURE.Diagnostic.Copies.readings,
  SHIGURE.Diagnostic.Copies.diagram,
  SHIGURE.Diagnostic.Copies.part,
  SHIGURE.Diagnostic.Copies.seen_iff,
  SHIGURE.Diagnostic.Copies.eval,
  SHIGURE.Diagnostic.Copies.fiber,
  SHIGURE.Diagnostic.Copies.partFiber,
  SHIGURE.Diagnostic.Copies.fiberIso,
  SHIGURE.Diagnostic.Copies.partFiberIso,
  SHIGURE.Diagnostic.Copies.finite_partFiber,
  SHIGURE.Diagnostic.Copies.restrictCycle,
  SHIGURE.Diagnostic.Copies.restrictCycle_val,
  SHIGURE.Diagnostic.Copies.componentClasses,
  SHIGURE.Diagnostic.Copies.componentClasses_surjective,
  SHIGURE.Diagnostic.Copies.ker_componentClasses,
  SHIGURE.Diagnostic.Copies.homologyEquiv,
  SHIGURE.Diagnostic.Copies.homologyEquiv_classOf,
  SHIGURE.Diagnostic.Copies.realization,
  SHIGURE.Diagnostic.Copies.realizationFiber,
  SHIGURE.Diagnostic.Copies.realizationFiberIso,
  SHIGURE.Diagnostic.Copies.finrank_realizationFiber,
  SHIGURE.Diagnostic.Copies.finrank_realizationFiber_at,
  SHIGURE.Diagnostic.Copies.zeroSet,
  SHIGURE.Diagnostic.Copies.mem_zeroSet,
  SHIGURE.Diagnostic.Copies.multiplicity,
  SHIGURE.Diagnostic.Copies.multiplicity_zeroSet,
  SHIGURE.Diagnostic.Copies.multiplicity_of_empty,
  SHIGURE.Diagnostic.Copies.Index,
  SHIGURE.Diagnostic.Copies.isEmpty_index_zero,
  SHIGURE.Diagnostic.Copies.r,
  SHIGURE.Diagnostic.Copies.g,
  SHIGURE.Diagnostic.Copies.h,
  SHIGURE.Diagnostic.Copies.h_of_eq_univ,
  SHIGURE.Diagnostic.Copies.g_mem_iff,
  SHIGURE.Diagnostic.Copies.indicator_iff,
  SHIGURE.Diagnostic.Copies.sum_indicator,
  SHIGURE.Diagnostic.Copies.insertLabel,
  SHIGURE.Diagnostic.Copies.insertLabel_value,
  SHIGURE.Diagnostic.Copies.seen_insert,
  SHIGURE.Diagnostic.Copies.zeroEquiv,
  SHIGURE.Diagnostic.Copies.zeroEquiv_apply,
  SHIGURE.Diagnostic.Copies.oneEquiv,
  SHIGURE.Diagnostic.Copies.oneEquiv_apply,
  SHIGURE.Diagnostic.Copies.twoEquiv,
  SHIGURE.Diagnostic.Copies.twoEquiv_apply,
  SHIGURE.Diagnostic.Copies.oneEquiv_d0,
  SHIGURE.Diagnostic.Copies.twoEquiv_d1,
  SHIGURE.Diagnostic.Copies.pair,
  SHIGURE.Diagnostic.Copies.paired,
  SHIGURE.Diagnostic.Copies.paired_mono,
  SHIGURE.Diagnostic.Copies.visible_copy,
  SHIGURE.Diagnostic.Copies.separate,
  SHIGURE.Diagnostic.Copies.pairFiberIso
]

end SHIGURE.AxiomAudit.Part5Copies

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Copies
