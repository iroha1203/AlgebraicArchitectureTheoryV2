import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.SplitBiprod
import Formal.SHIGURE.Part5.Diagnostics.SplitCell
import Formal.SHIGURE.Part5.Diagnostics.SplitDefect
import Formal.SHIGURE.Part5.Diagnostics.SplitHomology
import Formal.SHIGURE.Part5.Diagnostics.SplitInclude
import Formal.SHIGURE.Part5.Diagnostics.SplitKernel
import Formal.SHIGURE.Part5.Diagnostics.SplitLabel
import Formal.SHIGURE.Part5.Diagnostics.SplitLaw
import Formal.SHIGURE.Part5.Diagnostics.SplitLost
import Formal.SHIGURE.Part5.Diagnostics.SplitMap
import Formal.SHIGURE.Part5.Diagnostics.SplitProject
import Formal.SHIGURE.Part5.Diagnostics.SplitRow
import Formal.SHIGURE.Part5.Diagnostics.SplitSequence
import Formal.SHIGURE.Part5.Diagnostics.SplitSpaces
import Formal.SHIGURE.Part5.Diagnostics.SplitTerms
import Formal.SHIGURE.Part5.Diagnostics.SplitTest

/-! # 定理16.25 の有限直和の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Split

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Gluing.biprod_pi_bijective,
  SHIGURE.Diagnostic.Gluing.Area.singleCocycle,
  SHIGURE.Diagnostic.Gluing.Area.singleCocycle_val,
  SHIGURE.Diagnostic.Gluing.Area.singleEquiv,
  SHIGURE.Diagnostic.Gluing.Area.singleEquiv_classOf,
  SHIGURE.Diagnostic.Gluing.lawOne_defect_eq_sum,
  SHIGURE.Diagnostic.Gluing.Area.coord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.coord_includeQ,
  SHIGURE.Diagnostic.Gluing.Area.coord_unionKernel,
  SHIGURE.Diagnostic.Gluing.Global.kerMap_pi_bijective,
  SHIGURE.Diagnostic.Gluing.Global.quotMap_pi_bijective,
  SHIGURE.Diagnostic.Gluing.Global.bijective_iff_pi,
  SHIGURE.Diagnostic.Gluing.Area.single,
  SHIGURE.Diagnostic.Gluing.Area.single_cells,
  SHIGURE.Diagnostic.Gluing.Area.select,
  SHIGURE.Diagnostic.Gluing.Area.map_select,
  SHIGURE.Diagnostic.Gluing.Area.coord,
  SHIGURE.Diagnostic.Gluing.Area.coord_map,
  SHIGURE.Diagnostic.Gluing.single_compare,
  SHIGURE.Diagnostic.Gluing.single_compare_iff,
  SHIGURE.Diagnostic.Gluing.lawOne_iff_components,
  SHIGURE.Diagnostic.Gluing.Global.lostMap,
  SHIGURE.Diagnostic.Gluing.Global.lostMap_val,
  SHIGURE.Diagnostic.Gluing.Global.lostMap_pi_bijective,
  SHIGURE.Diagnostic.Gluing.Area.part_select,
  SHIGURE.Diagnostic.Gluing.Area.coord_one,
  SHIGURE.Diagnostic.Gluing.Area.comparisonOne_iff,
  SHIGURE.Diagnostic.Gluing.Area.coord_meet,
  SHIGURE.Diagnostic.Gluing.Area.local_select,
  SHIGURE.Diagnostic.Gluing.Area.coord_q,
  SHIGURE.Diagnostic.Gluing.Area.coord_p,
  SHIGURE.Diagnostic.Gluing.Area.local_inverse_select,
  SHIGURE.Diagnostic.Gluing.Area.coord_projectZ,
  SHIGURE.Diagnostic.Gluing.Area.rowSelect,
  SHIGURE.Diagnostic.Gluing.Area.rowSelect_τ₁,
  SHIGURE.Diagnostic.Gluing.Area.rowSelect_τ₂,
  SHIGURE.Diagnostic.Gluing.Area.rowSelect_τ₃,
  SHIGURE.Diagnostic.Gluing.Area.localSelect,
  SHIGURE.Diagnostic.Gluing.Area.toLocal_select,
  SHIGURE.Diagnostic.Gluing.Area.toMeet_select,
  SHIGURE.Diagnostic.Gluing.Area.delta_select,
  SHIGURE.Diagnostic.Gluing.law_terms,
  SHIGURE.Diagnostic.Gluing.law_kernel_coord,
  SHIGURE.Diagnostic.Gluing.law_include_coord,
  SHIGURE.Diagnostic.Gluing.law_project_coord,
  SHIGURE.Diagnostic.Gluing.Area.localSelect_bijective,
  SHIGURE.Diagnostic.Gluing.Area.coord_diff,
  SHIGURE.Diagnostic.Gluing.Area.qCoord,
  SHIGURE.Diagnostic.Gluing.Area.pCoord,
  SHIGURE.Diagnostic.Gluing.Area.qCoord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.pCoord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.coord_j,
  SHIGURE.Diagnostic.Gluing.Area.coord_t,
  SHIGURE.Diagnostic.Gluing.Area.kerQCoord,
  SHIGURE.Diagnostic.Gluing.Area.kerUCoord,
  SHIGURE.Diagnostic.Gluing.Area.cokerQCoord,
  SHIGURE.Diagnostic.Gluing.Area.cokerUCoord,
  SHIGURE.Diagnostic.Gluing.Area.lostCoord,
  SHIGURE.Diagnostic.Gluing.Area.kerQCoord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.kerUCoord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.cokerQCoord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.cokerUCoord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.lostCoord_bijective,
  SHIGURE.Diagnostic.Gluing.Area.twice,
  SHIGURE.Diagnostic.Gluing.Area.twice_select,
  SHIGURE.Diagnostic.Gluing.Area.twice_coord
]

end SHIGURE.AxiomAudit.Part5Split

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Split
