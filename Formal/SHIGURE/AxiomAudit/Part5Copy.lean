import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.CopyBase
import Formal.SHIGURE.Part5.Diagnostics.CopyCoker
import Formal.SHIGURE.Part5.Diagnostics.CopyCompare
import Formal.SHIGURE.Part5.Diagnostics.CopyDifference
import Formal.SHIGURE.Part5.Diagnostics.CopyFailure
import Formal.SHIGURE.Part5.Diagnostics.CopyFull
import Formal.SHIGURE.Part5.Diagnostics.CopyHidden
import Formal.SHIGURE.Part5.Diagnostics.CopyLow
import Formal.SHIGURE.Part5.Diagnostics.CopySelected
import Formal.SHIGURE.Part5.Diagnostics.CopySplit
import Formal.SHIGURE.Part5.Diagnostics.CopyTest
import Formal.SHIGURE.Part5.Diagnostics.CopyTop
import Formal.SHIGURE.Part5.Diagnostics.CopyTriangle
import Formal.SHIGURE.Part5.Diagnostics.CopyTriangleAfter
import Formal.SHIGURE.Part5.Diagnostics.CopyVisible

/-! # 例16.23 の面複製と二次の余核の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Copy

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Duplicate.faces,
  SHIGURE.Diagnostic.Duplicate.sides,
  SHIGURE.Diagnostic.Duplicate.collapse,
  SHIGURE.Diagnostic.Duplicate.collapse_low,
  SHIGURE.Diagnostic.Duplicate.collapse_single,
  SHIGURE.Diagnostic.Duplicate.pull_apply,
  SHIGURE.Diagnostic.Duplicate.cells,
  SHIGURE.Diagnostic.Duplicate.support,
  SHIGURE.Diagnostic.Duplicate.support_eq,
  SHIGURE.Diagnostic.Duplicate.mono,
  SHIGURE.Diagnostic.Duplicate.delta,
  SHIGURE.Diagnostic.Duplicate.delta_top,
  SHIGURE.Diagnostic.Duplicate.delta_surjective,
  SHIGURE.Diagnostic.Duplicate.range_compare,
  SHIGURE.Diagnostic.Duplicate.coker,
  SHIGURE.Diagnostic.Duplicate.coker_top,
  SHIGURE.Diagnostic.Duplicate.compare_injective,
  SHIGURE.Diagnostic.Duplicate.compare_bijective,
  SHIGURE.Diagnostic.Duplicate.d1_equal,
  SHIGURE.Diagnostic.Duplicate.difference,
  SHIGURE.Diagnostic.Duplicate.difference_top,
  SHIGURE.Diagnostic.Duplicate.difference_surjective,
  SHIGURE.Diagnostic.Duplicate.difference_compare,
  SHIGURE.Diagnostic.Duplicate.triangle_first_bijective,
  SHIGURE.Diagnostic.Duplicate.triangle_nonzero,
  SHIGURE.Diagnostic.Duplicate.triangle_no_equiv,
  SHIGURE.Diagnostic.Duplicate.forgetCopy,
  SHIGURE.Diagnostic.Duplicate.forgetCopy_none,
  SHIGURE.Diagnostic.Duplicate.forgetCopy_left,
  SHIGURE.Diagnostic.Duplicate.fresh,
  SHIGURE.Diagnostic.Duplicate.names,
  SHIGURE.Diagnostic.Duplicate.retract,
  SHIGURE.Diagnostic.Duplicate.retract_eq,
  SHIGURE.Diagnostic.Duplicate.fullSplit,
  SHIGURE.Diagnostic.Duplicate.fullSplit_apply,
  SHIGURE.Diagnostic.Duplicate.fullSplit_new,
  SHIGURE.Diagnostic.Duplicate.fullSplit_boundary,
  SHIGURE.Diagnostic.Duplicate.low,
  SHIGURE.Diagnostic.Duplicate.high,
  SHIGURE.Diagnostic.Duplicate.fullCoker,
  SHIGURE.Diagnostic.Duplicate.fullCoker_top,
  SHIGURE.Diagnostic.Duplicate.retract_supported,
  SHIGURE.Diagnostic.Duplicate.visibleCollapse_restrict,
  SHIGURE.Diagnostic.Duplicate.hiddenEquiv,
  SHIGURE.Diagnostic.Duplicate.hiddenEquiv_apply,
  SHIGURE.Diagnostic.Duplicate.hidden_bijective,
  SHIGURE.Diagnostic.Duplicate.zero_bijective,
  SHIGURE.Diagnostic.Duplicate.low_bijective,
  SHIGURE.Diagnostic.Duplicate.project_surjective,
  SHIGURE.Diagnostic.Duplicate.visibleCollapse,
  SHIGURE.Diagnostic.Duplicate.visibleCollapse_low,
  SHIGURE.Diagnostic.Duplicate.visibleCollapse_single,
  SHIGURE.Diagnostic.Duplicate.visible_low_bijective,
  SHIGURE.Diagnostic.Duplicate.visible_compare_injective,
  SHIGURE.Diagnostic.Duplicate.visibleSplit,
  SHIGURE.Diagnostic.Duplicate.visibleSplit_apply,
  SHIGURE.Diagnostic.Duplicate.visibleSplit_symm_zero_one,
  SHIGURE.Diagnostic.Duplicate.boundary2_visibleSplit,
  SHIGURE.Diagnostic.Duplicate.visibleCoker,
  SHIGURE.Diagnostic.Duplicate.visibleCoker_top,
  SHIGURE.Diagnostic.Duplicate.split,
  SHIGURE.Diagnostic.Duplicate.split_fst,
  SHIGURE.Diagnostic.Duplicate.split_snd,
  SHIGURE.Diagnostic.Duplicate.split_symm_apply,
  SHIGURE.Diagnostic.Duplicate.split_symm_zero_one,
  SHIGURE.Diagnostic.Duplicate.boundary2_split,
  SHIGURE.Diagnostic.Duplicate.boundary2_split_symm,
  SHIGURE.Diagnostic.Duplicate.loop_difference,
  SHIGURE.Diagnostic.Duplicate.loop_equal,
  SHIGURE.Diagnostic.Duplicate.loop_not_in_range,
  SHIGURE.Diagnostic.Duplicate.loop_seen,
  SHIGURE.Diagnostic.Duplicate.loop_hidden,
  SHIGURE.Diagnostic.Duplicate.closed,
  SHIGURE.Diagnostic.Duplicate.topClass,
  SHIGURE.Diagnostic.Duplicate.topClass_eq,
  SHIGURE.Diagnostic.Duplicate.top_surjective,
  SHIGURE.Diagnostic.Duplicate.top_zero,
  SHIGURE.Diagnostic.Duplicate.compare,
  SHIGURE.Diagnostic.Duplicate.compare_top,
  SHIGURE.Diagnostic.Duplicate.triangle,
  SHIGURE.Diagnostic.Duplicate.triangleSupport,
  SHIGURE.Diagnostic.Duplicate.triangle_mono,
  SHIGURE.Diagnostic.Duplicate.triangle_full,
  SHIGURE.Diagnostic.Duplicate.triangle_visible,
  SHIGURE.Diagnostic.Duplicate.triangle_one,
  SHIGURE.Diagnostic.Duplicate.triangle_two,
  SHIGURE.Diagnostic.Duplicate.triangle_after_full,
  SHIGURE.Diagnostic.Duplicate.triangle_after_one,
  SHIGURE.Diagnostic.Duplicate.triangleAfterEquiv,
  SHIGURE.Diagnostic.Duplicate.triangle_after_equiv_top,
  SHIGURE.Diagnostic.Duplicate.SeenFace,
  SHIGURE.Diagnostic.Duplicate.project,
  SHIGURE.Diagnostic.Duplicate.includeFace,
  SHIGURE.Diagnostic.Duplicate.project_val,
  SHIGURE.Diagnostic.Duplicate.includeFace_val,
  SHIGURE.Diagnostic.Duplicate.visible_eq,
  SHIGURE.Diagnostic.Duplicate.left,
  SHIGURE.Diagnostic.Duplicate.extra,
  SHIGURE.Diagnostic.Duplicate.extra_val,
  SHIGURE.Diagnostic.Duplicate.project_extra,
  SHIGURE.Diagnostic.Duplicate.extra_not_mem,
  SHIGURE.Diagnostic.Duplicate.cases_extra,
  SHIGURE.Diagnostic.Duplicate.project_bijective
]

end SHIGURE.AxiomAudit.Part5Copy

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Copy
