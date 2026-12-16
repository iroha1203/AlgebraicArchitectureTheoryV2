import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.GapClass
import Formal.SHIGURE.Part4.Ariadne.GapComparison
import Formal.SHIGURE.Part4.Ariadne.GapCriterion
import Formal.SHIGURE.Part4.Ariadne.GapData
import Formal.SHIGURE.Part4.Ariadne.GapExample
import Formal.SHIGURE.Part4.Ariadne.GapTest

/-! # Kernel audit for specified repairs in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Gap

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Gap.selfForget,
  SHIGURE.Ariadne.Gap.selfAdditive,
  SHIGURE.Ariadne.Gap.selfHomology,
  SHIGURE.Ariadne.Gap.cls,
  SHIGURE.Ariadne.Gap.cls_zero_iff,
  SHIGURE.Ariadne.Gap.arrow_iff,
  SHIGURE.Ariadne.Gap.native_closed,
  SHIGURE.Ariadne.Gap.overlapClass,
  SHIGURE.Ariadne.Gap.reident_iff,
  SHIGURE.Ariadne.Gap.between,
  SHIGURE.Ariadne.Gap.d0_eq_between_iff,
  SHIGURE.Ariadne.Gap.closed,
  SHIGURE.Ariadne.Gap.z,
  SHIGURE.Ariadne.Gap.z_eq,
  SHIGURE.Ariadne.Gap.z_closed,
  SHIGURE.Ariadne.ReferenceExample.constantLoops,
  SHIGURE.Ariadne.ReferenceExample.constantLoops_op,
  SHIGURE.Ariadne.ReferenceExample.constantLoops_reident_iff,
  SHIGURE.Ariadne.ReferenceExample.constantLoops_zero,
  SHIGURE.Ariadne.ReferenceExample.constantLoops_ne
]

end SHIGURE.AxiomAudit.Part4Gap

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Gap
