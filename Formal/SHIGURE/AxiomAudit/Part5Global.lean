import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.GlobalActualTest
import Formal.SHIGURE.Part5.Diagnostics.GlobalArea
import Formal.SHIGURE.Part5.Diagnostics.GlobalCoker
import Formal.SHIGURE.Part5.Diagnostics.GlobalComponent
import Formal.SHIGURE.Part5.Diagnostics.GlobalConjugate
import Formal.SHIGURE.Part5.Diagnostics.GlobalCount
import Formal.SHIGURE.Part5.Diagnostics.GlobalCriterion
import Formal.SHIGURE.Part5.Diagnostics.GlobalExact
import Formal.SHIGURE.Part5.Diagnostics.GlobalFocus
import Formal.SHIGURE.Part5.Diagnostics.GlobalIso
import Formal.SHIGURE.Part5.Diagnostics.GlobalKernel
import Formal.SHIGURE.Part5.Diagnostics.GlobalLaw
import Formal.SHIGURE.Part5.Diagnostics.GlobalLocal
import Formal.SHIGURE.Part5.Diagnostics.GlobalLost
import Formal.SHIGURE.Part5.Diagnostics.GlobalQuot
import Formal.SHIGURE.Part5.Diagnostics.GlobalRow
import Formal.SHIGURE.Part5.Diagnostics.GlobalSnake
import Formal.SHIGURE.Part5.Diagnostics.GlobalSquare
import Formal.SHIGURE.Part5.Diagnostics.GlobalSum
import Formal.SHIGURE.Part5.Diagnostics.GlobalTest

/-! # 定理16.25 の大域一次比較の核と余核の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Global

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Gluing.cover_local,
  SHIGURE.Diagnostic.Gluing.cover_conditions,
  SHIGURE.Diagnostic.Gluing.Area.QSpace,
  SHIGURE.Diagnostic.Gluing.Area.PSpace,
  SHIGURE.Diagnostic.Gluing.Area.j,
  SHIGURE.Diagnostic.Gluing.Area.t,
  SHIGURE.Diagnostic.Gluing.Area.j_mk,
  SHIGURE.Diagnostic.Gluing.Area.t_val,
  SHIGURE.Diagnostic.Gluing.Area.j_injective,
  SHIGURE.Diagnostic.Gluing.Area.j_t_exact,
  SHIGURE.Diagnostic.Gluing.Area.t_surjective,
  SHIGURE.Diagnostic.Gluing.Area.finite_part,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onLeft_injective,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onRight_surjective,
  SHIGURE.Diagnostic.Gluing.Global.Snake.coker_exact,
  SHIGURE.Diagnostic.Gluing.componentQ,
  SHIGURE.Diagnostic.Gluing.componentLost,
  SHIGURE.Diagnostic.Gluing.component_iff,
  SHIGURE.Diagnostic.Gluing.component_defect,
  SHIGURE.Diagnostic.Gluing.Global.defect_congr,
  SHIGURE.Diagnostic.Gluing.Global.criterion,
  SHIGURE.Diagnostic.Gluing.Global.count,
  SHIGURE.Diagnostic.Gluing.Area.global_iff,
  SHIGURE.Diagnostic.Gluing.Area.global_defect,
  SHIGURE.Diagnostic.Gluing.Global.enter_injective,
  SHIGURE.Diagnostic.Gluing.Global.leave_surjective,
  SHIGURE.Diagnostic.Gluing.Global.enter_leave_exact,
  SHIGURE.Diagnostic.Gluing.cellComparison,
  SHIGURE.Diagnostic.Gluing.cellComparison_comm,
  SHIGURE.Diagnostic.Gluing.focus_bijective_iff,
  SHIGURE.Diagnostic.Gluing.Area.local_bijective,
  SHIGURE.Diagnostic.Gluing.Area.pMap_injective,
  SHIGURE.Diagnostic.Gluing.Area.pCoker,
  SHIGURE.Diagnostic.Gluing.Area.unionKernel,
  SHIGURE.Diagnostic.Gluing.Area.unionKernel_symm_val,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onKer_bijective,
  SHIGURE.Diagnostic.Gluing.Global.Snake.kernelEquiv,
  SHIGURE.Diagnostic.Gluing.Global.Snake.kernelEquiv_symm_val,
  SHIGURE.Diagnostic.Gluing.lawOne,
  SHIGURE.Diagnostic.Gluing.law_iff,
  SHIGURE.Diagnostic.Gluing.law_defect,
  SHIGURE.Diagnostic.Gluing.Area.comparisonOne,
  SHIGURE.Diagnostic.Gluing.Area.compare_diff,
  SHIGURE.Diagnostic.Gluing.Area.qMap,
  SHIGURE.Diagnostic.Gluing.Area.pMap,
  SHIGURE.Diagnostic.Gluing.Area.lostSpace,
  SHIGURE.Diagnostic.Gluing.Area.qMap_mk,
  SHIGURE.Diagnostic.Gluing.Area.pMap_val,
  SHIGURE.Diagnostic.Gluing.Area.compare_j,
  SHIGURE.Diagnostic.Gluing.Area.compare_t,
  SHIGURE.Diagnostic.Gluing.Global.kerMap_injective,
  SHIGURE.Diagnostic.Gluing.Global.toLost,
  SHIGURE.Diagnostic.Gluing.Global.toLost_val,
  SHIGURE.Diagnostic.Gluing.Global.toLost_surjective,
  SHIGURE.Diagnostic.Gluing.Global.kerMap_toLost_exact,
  SHIGURE.Diagnostic.Gluing.Global.lostEquiv,
  SHIGURE.Diagnostic.Gluing.Global.lostEquiv_mk,
  SHIGURE.Diagnostic.Gluing.Area.includeQ,
  SHIGURE.Diagnostic.Gluing.Area.includeQ_mk,
  SHIGURE.Diagnostic.Gluing.Area.projectZ,
  SHIGURE.Diagnostic.Gluing.Area.projectZ_mk,
  SHIGURE.Diagnostic.Gluing.Area.includeQ_injective,
  SHIGURE.Diagnostic.Gluing.Area.includeQ_projectZ_exact,
  SHIGURE.Diagnostic.Gluing.Area.projectZ_surjective,
  SHIGURE.Diagnostic.Gluing.Global.Left,
  SHIGURE.Diagnostic.Gluing.Global.Right,
  SHIGURE.Diagnostic.Gluing.Global.enter,
  SHIGURE.Diagnostic.Gluing.Global.enter_mk,
  SHIGURE.Diagnostic.Gluing.Global.leave,
  SHIGURE.Diagnostic.Gluing.Global.leave_val,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onKer,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onKer_val,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onLeft,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onLeft_mk,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onRight,
  SHIGURE.Diagnostic.Gluing.Global.Snake.onRight_mk,
  SHIGURE.Diagnostic.Gluing.Global.quotMap,
  SHIGURE.Diagnostic.Gluing.Global.quotMap_mk,
  SHIGURE.Diagnostic.Gluing.Global.kerMap,
  SHIGURE.Diagnostic.Gluing.Global.kerMap_val,
  SHIGURE.Diagnostic.Gluing.Global.lost,
  SHIGURE.Diagnostic.Gluing.Area.map_f_zero_comp_sumEquiv0,
  SHIGURE.Diagnostic.Gluing.Area.map_f_one_comp_sumEquiv1,
  SHIGURE.Diagnostic.Gluing.Area.map_f_two_comp_sumEquiv2,
  SHIGURE.Diagnostic.Gluing.Global.pair_enter,
  SHIGURE.Diagnostic.Gluing.Global.lost_one,
  SHIGURE.Diagnostic.Gluing.Global.kerMap_failure
]

end SHIGURE.AxiomAudit.Part5Global

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Global
