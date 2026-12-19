import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.GlueActualTest
import Formal.SHIGURE.Part5.Diagnostics.GlueArea
import Formal.SHIGURE.Part5.Diagnostics.GlueComparison
import Formal.SHIGURE.Part5.Diagnostics.GlueCoords
import Formal.SHIGURE.Part5.Diagnostics.GlueDegree
import Formal.SHIGURE.Part5.Diagnostics.GlueExact
import Formal.SHIGURE.Part5.Diagnostics.GlueFocus
import Formal.SHIGURE.Part5.Diagnostics.GlueFunctions
import Formal.SHIGURE.Part5.Diagnostics.GlueMap
import Formal.SHIGURE.Part5.Diagnostics.GlueProd
import Formal.SHIGURE.Part5.Diagnostics.GlueRow
import Formal.SHIGURE.Part5.Diagnostics.GlueShort
import Formal.SHIGURE.Part5.Diagnostics.GlueSquare
import Formal.SHIGURE.Part5.Diagnostics.GlueTest
import Formal.SHIGURE.Part5.Diagnostics.GlueUnit

/-! # 定理16.24 の二領域の短完全列と比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Glue

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Gluing.common_section,
  SHIGURE.Diagnostic.Gluing.bothFace,
  SHIGURE.Diagnostic.Gluing.bothFace_zero,
  SHIGURE.Diagnostic.Gluing.Area,
  SHIGURE.Diagnostic.Gluing.Area.cells,
  SHIGURE.Diagnostic.Gluing.Area.complex,
  SHIGURE.Diagnostic.Gluing.Area.part,
  SHIGURE.Diagnostic.Gluing.Area.cells_part,
  SHIGURE.Diagnostic.Gluing.Area.paired,
  SHIGURE.Diagnostic.Gluing.Area.meet,
  SHIGURE.Diagnostic.Gluing.Area.Seen,
  SHIGURE.Diagnostic.Gluing.Area.union_iff,
  SHIGURE.Diagnostic.Gluing.Area.meet_iff,
  SHIGURE.Diagnostic.Gluing.Area.partMap,
  SHIGURE.Diagnostic.Gluing.Area.partMap_eq,
  SHIGURE.Diagnostic.Gluing.Area.mapsSupport_meet,
  SHIGURE.Diagnostic.Gluing.Area.meetMap,
  SHIGURE.Diagnostic.Gluing.Area.meetMap_eq,
  SHIGURE.Diagnostic.Gluing.ofInput,
  SHIGURE.Diagnostic.Gluing.ofInput_support,
  SHIGURE.Diagnostic.Gluing.ofInput_values,
  SHIGURE.Diagnostic.Gluing.ofInput_partMap_eq_comparison,
  SHIGURE.Diagnostic.Gluing.Area.map_zero_apply,
  SHIGURE.Diagnostic.Gluing.Area.map_one_apply,
  SHIGURE.Diagnostic.Gluing.Area.map_two_apply,
  SHIGURE.Diagnostic.Gluing.Area.row_f_zero,
  SHIGURE.Diagnostic.Gluing.Area.row_g_zero,
  SHIGURE.Diagnostic.Gluing.Area.row_g_zero_section,
  SHIGURE.Diagnostic.Gluing.Area.short_zero,
  SHIGURE.Diagnostic.Gluing.Area.row_f_one,
  SHIGURE.Diagnostic.Gluing.Area.row_g_one,
  SHIGURE.Diagnostic.Gluing.Area.row_g_one_section,
  SHIGURE.Diagnostic.Gluing.Area.short_one,
  SHIGURE.Diagnostic.Gluing.Area.row_f_two,
  SHIGURE.Diagnostic.Gluing.Area.row_g_two,
  SHIGURE.Diagnostic.Gluing.Area.row_g_two_section,
  SHIGURE.Diagnostic.Gluing.Area.short_two,
  SHIGURE.Diagnostic.Gluing.short_of_coordinates,
  SHIGURE.Diagnostic.Gluing.short_of_isZero,
  SHIGURE.Diagnostic.Gluing.Area.focus,
  SHIGURE.Diagnostic.Gluing.Area.focus_cells_part,
  SHIGURE.Diagnostic.Gluing.Area.focus_cells_meet,
  SHIGURE.Diagnostic.Gluing.Area.focus_short,
  SHIGURE.Diagnostic.Gluing.Area.focus_naturality,
  SHIGURE.Diagnostic.Gluing.ofInput_component,
  SHIGURE.Diagnostic.Gluing.lawRowMap,
  SHIGURE.Diagnostic.Gluing.lawRowMap_eq,
  SHIGURE.Diagnostic.Gluing.Values,
  SHIGURE.Diagnostic.Gluing.Overlap,
  SHIGURE.Diagnostic.Gluing.diagonal,
  SHIGURE.Diagnostic.Gluing.diagonal_fst_apply,
  SHIGURE.Diagnostic.Gluing.diagonal_snd_apply,
  SHIGURE.Diagnostic.Gluing.diff,
  SHIGURE.Diagnostic.Gluing.diff_apply,
  SHIGURE.Diagnostic.Gluing.diagonal_injective,
  SHIGURE.Diagnostic.Gluing.diagonal_diff_exact,
  SHIGURE.Diagnostic.Gluing.zeroExtend,
  SHIGURE.Diagnostic.Gluing.zeroExtend_fst_apply,
  SHIGURE.Diagnostic.Gluing.zeroExtend_snd,
  SHIGURE.Diagnostic.Gluing.diff_zeroExtend,
  SHIGURE.Diagnostic.Gluing.diff_surjective,
  SHIGURE.Diagnostic.Gluing.Area.component,
  SHIGURE.Diagnostic.Gluing.Area.map,
  SHIGURE.Diagnostic.Gluing.Area.map_eq,
  SHIGURE.Diagnostic.Gluing.Area.map_comp,
  SHIGURE.Diagnostic.Gluing.Area.map_congr,
  SHIGURE.Diagnostic.Gluing.prodEquiv,
  SHIGURE.Diagnostic.Gluing.prodEquiv_apply,
  SHIGURE.Diagnostic.Gluing.prodEquiv_lift,
  SHIGURE.Diagnostic.Gluing.desc_prodEquiv,
  SHIGURE.Diagnostic.Gluing.Area.res,
  SHIGURE.Diagnostic.Gluing.Area.fst_support,
  SHIGURE.Diagnostic.Gluing.Area.fstRes,
  SHIGURE.Diagnostic.Gluing.Area.snd_support,
  SHIGURE.Diagnostic.Gluing.Area.sndRes,
  SHIGURE.Diagnostic.Gluing.Area.res_meet,
  SHIGURE.Diagnostic.Gluing.Area.row,
  SHIGURE.Diagnostic.Gluing.Area.res_eq,
  SHIGURE.Diagnostic.Gluing.Area.fstRes_eq,
  SHIGURE.Diagnostic.Gluing.Area.sndRes_eq,
  SHIGURE.Diagnostic.Gluing.Area.row_f,
  SHIGURE.Diagnostic.Gluing.Area.row_g,
  SHIGURE.Diagnostic.Gluing.Area.isZero_X,
  SHIGURE.Diagnostic.Gluing.Area.short,
  SHIGURE.Diagnostic.Gluing.Area.partMap_res,
  SHIGURE.Diagnostic.Gluing.Area.partMap_fstRes,
  SHIGURE.Diagnostic.Gluing.Area.partMap_sndRes,
  SHIGURE.Diagnostic.Gluing.Area.rowMap,
  SHIGURE.Diagnostic.Gluing.Area.rowMap_τ₁,
  SHIGURE.Diagnostic.Gluing.Area.rowMap_τ₂,
  SHIGURE.Diagnostic.Gluing.Area.rowMap_τ₃,
  SHIGURE.Diagnostic.Gluing.pair,
  SHIGURE.Diagnostic.Gluing.common,
  SHIGURE.Diagnostic.Gluing.separate_points,
  SHIGURE.Diagnostic.Gluing.no_common_point,
  SHIGURE.Diagnostic.Gluing.common_d1,
  SHIGURE.Diagnostic.Gluing.Area.unitIso,
  SHIGURE.Diagnostic.Gluing.Area.unitIso_hom_f_zero_apply,
  SHIGURE.Diagnostic.Gluing.Area.unitIso_hom_f_one_apply,
  SHIGURE.Diagnostic.Gluing.Area.unitIso_hom_f_two_apply,
  SHIGURE.Diagnostic.Gluing.Area.unitIso_naturality
]

end SHIGURE.AxiomAudit.Part5Glue

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Glue
