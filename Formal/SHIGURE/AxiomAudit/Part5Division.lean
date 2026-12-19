import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.DivideApplication
import Formal.SHIGURE.Part5.Diagnostics.DivideCells
import Formal.SHIGURE.Part5.Diagnostics.DivideForward
import Formal.SHIGURE.Part5.Diagnostics.DivideInverseTest
import Formal.SHIGURE.Part5.Diagnostics.DivideNames
import Formal.SHIGURE.Part5.Diagnostics.DivideOccurrence
import Formal.SHIGURE.Part5.Diagnostics.DivideOldSupport
import Formal.SHIGURE.Part5.Diagnostics.DividePattern
import Formal.SHIGURE.Part5.Diagnostics.DivideRecover
import Formal.SHIGURE.Part5.Diagnostics.DivideRename
import Formal.SHIGURE.Part5.Diagnostics.DivideRetract
import Formal.SHIGURE.Part5.Diagnostics.DivideSection
import Formal.SHIGURE.Part5.Diagnostics.DivideSectionSupport
import Formal.SHIGURE.Part5.Diagnostics.DivideStrong
import Formal.SHIGURE.Part5.Diagnostics.DivideSupport
import Formal.SHIGURE.Part5.Diagnostics.DivideSupported
import Formal.SHIGURE.Part5.Diagnostics.DivideTest

/-! # 定理16.22 の辺分割と再三角形化の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Division

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Deformation.Division.Pattern.strong,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.strong_supported,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.visible,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.visibleEquiv,
  SHIGURE.Diagnostic.Deformation.Division.Occ,
  SHIGURE.Diagnostic.Deformation.Division.Link,
  SHIGURE.Diagnostic.Deformation.Division.link,
  SHIGURE.Diagnostic.Deformation.Division.link_of_eq,
  SHIGURE.Diagnostic.Deformation.Division.link_of_ne,
  SHIGURE.Diagnostic.Deformation.Division.original,
  SHIGURE.Diagnostic.Deformation.Division.original_kept,
  SHIGURE.Diagnostic.Deformation.Division.original_occ,
  SHIGURE.Diagnostic.Deformation.Division.original_link,
  SHIGURE.Diagnostic.Deformation.Division.cells,
  SHIGURE.Diagnostic.Deformation.Division.c_ends,
  SHIGURE.Diagnostic.Deformation.Division.b_ends,
  SHIGURE.Diagnostic.Deformation.Division.link_ends,
  SHIGURE.Diagnostic.Deformation.Division.center_side,
  SHIGURE.Diagnostic.Deformation.Division.extra_sides,
  SHIGURE.Diagnostic.Deformation.Division.link_eq_inr,
  SHIGURE.Diagnostic.Deformation.Division.pattern,
  SHIGURE.Diagnostic.Deformation.Division.loop_no_pattern,
  SHIGURE.Diagnostic.Deformation.Division.recovered_triple,
  SHIGURE.Diagnostic.Deformation.Division.bareFull,
  SHIGURE.Diagnostic.Deformation.Division.recovered_bare,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.edgeNames,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.edgeNames_c,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.edgeNames_b,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.edgeNames_d,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.edgeNames_kept,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.faceNames,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.faceNames_central,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.faceNames_t,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.central,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.occurrence,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.occurrence_val,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.occurrence_injective,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.occurrence_surjective,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.occurrences,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.occurrences_apply,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.occurrences_symm,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.oldSupport,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.oldSupport_vertex,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.oldSupport_some,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.oldSupport_none,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.oldSupport_face,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.replace_support,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.old_mono,
  SHIGURE.Diagnostic.Deformation.Division.Pattern,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.finite,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.ends,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.center_side,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.center_injective,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.Vertex,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.Kept,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.Central,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.other,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.replace,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.replace_of_mem,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.replace_of_notMem,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.src,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.tgt,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.restored_ends,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.kept_ends,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.replace_ends,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.old,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.old_side,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.link_names,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.rename,
  SHIGURE.Diagnostic.Deformation.Division.Pattern.rename_eq,
  SHIGURE.Diagnostic.Deformation.Division.r,
  SHIGURE.Diagnostic.Deformation.Division.r_v,
  SHIGURE.Diagnostic.Deformation.Division.r_e,
  SHIGURE.Diagnostic.Deformation.Division.r_f,
  SHIGURE.Diagnostic.Deformation.Division.r_supported,
  SHIGURE.Diagnostic.Deformation.Division.extra,
  SHIGURE.Diagnostic.Deformation.Division.extra_of_eq,
  SHIGURE.Diagnostic.Deformation.Division.extra_of_ne,
  SHIGURE.Diagnostic.Deformation.Division.s,
  SHIGURE.Diagnostic.Deformation.Division.s_v,
  SHIGURE.Diagnostic.Deformation.Division.s_e,
  SHIGURE.Diagnostic.Deformation.Division.s_f,
  SHIGURE.Diagnostic.Deformation.Division.s_supported,
  SHIGURE.Diagnostic.Deformation.Division.h₀,
  SHIGURE.Diagnostic.Deformation.Division.h₁,
  SHIGURE.Diagnostic.Deformation.Division.h₀_single,
  SHIGURE.Diagnostic.Deformation.Division.h₁_single,
  SHIGURE.Diagnostic.Deformation.Division.strong,
  SHIGURE.Diagnostic.Deformation.Division.support,
  SHIGURE.Diagnostic.Deformation.Division.support_split,
  SHIGURE.Diagnostic.Deformation.Division.support_occ,
  SHIGURE.Diagnostic.Deformation.Division.support_center,
  SHIGURE.Diagnostic.Deformation.Division.mono,
  SHIGURE.Diagnostic.Deformation.Division.strong_supported,
  SHIGURE.Diagnostic.Deformation.Division.visible,
  SHIGURE.Diagnostic.Deformation.Division.triple,
  SHIGURE.Diagnostic.Deformation.Division.triple_injective,
  SHIGURE.Diagnostic.Deformation.Division.triple_boundary,
  SHIGURE.Diagnostic.Deformation.Division.bare,
  SHIGURE.Diagnostic.Deformation.Division.bare_empty
]

end SHIGURE.AxiomAudit.Part5Division

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Division
