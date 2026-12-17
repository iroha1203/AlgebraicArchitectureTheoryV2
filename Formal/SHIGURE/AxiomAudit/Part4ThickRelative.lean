import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickArrows
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickComparison
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConstraints
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelative
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeDefect
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeMaps
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRestrict
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRetainPath
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRetainScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScopeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSolutions

/-! # Kernel audit for relative affine cochains, lifts and vertex comparisons -/

namespace SHIGURE.AxiomAudit.Part4ThickRelative

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Source.Labels,
  SHIGURE.AffineReduction.Core.Source.arrow_iff,
  SHIGURE.AffineReduction.Core.Source.preserves,
  SHIGURE.AffineReduction.Core.Source.label,
  SHIGURE.AffineReduction.Core.Source.identify,
  SHIGURE.AffineReduction.Core.Source.arrows,
  SHIGURE.AffineReduction.Core.Source.identify_apply,
  SHIGURE.AffineReduction.Core.Source.Respects,
  SHIGURE.AffineReduction.Core.Source.Keeps,
  SHIGURE.AffineReduction.Core.Source.Actual,
  SHIGURE.AffineReduction.Core.Source.Arrow,
  SHIGURE.AffineReduction.Core.Source.same_edge,
  SHIGURE.AffineReduction.Core.Source.keeps_iff,
  SHIGURE.AffineReduction.Core.vanishOn,
  SHIGURE.AffineReduction.Core.vanishOn_eq_pi,
  SHIGURE.AffineReduction.Core.locked,
  SHIGURE.AffineReduction.Core.allowed,
  SHIGURE.AffineReduction.Core.vertices,
  SHIGURE.AffineReduction.Core.faces,
  SHIGURE.AffineReduction.Core.triples,
  SHIGURE.AffineReduction.Core.permitted,
  SHIGURE.AffineReduction.Core.vertex_iff,
  SHIGURE.AffineReduction.Core.Source.respects_of_fixed,
  SHIGURE.AffineReduction.Core.Source.marked,
  SHIGURE.AffineReduction.Core.Source.marked_closed,
  SHIGURE.AffineReduction.Core.r0,
  SHIGURE.AffineReduction.Core.r1,
  SHIGURE.AffineReduction.Core.r2,
  SHIGURE.AffineReduction.Core.r0_val,
  SHIGURE.AffineReduction.Core.r1_val,
  SHIGURE.AffineReduction.Core.r2_val,
  SHIGURE.AffineReduction.Core.r1_r0,
  SHIGURE.AffineReduction.Core.r2_r1,
  SHIGURE.AffineReduction.Test.negativeLoop,
  SHIGURE.AffineReduction.Test.loopLayout,
  SHIGURE.AffineReduction.Test.allowed_empty_iff,
  SHIGURE.AffineReduction.Test.identity_correction_allowed,
  SHIGURE.AffineReduction.Test.negative_correction_forbidden,
  SHIGURE.AffineReduction.Test.correction_allowed_univ,
  SHIGURE.AffineReduction.Test.unitVertex,
  SHIGURE.AffineReduction.Test.unitVertex_d0,
  SHIGURE.AffineReduction.Test.unitVertex_forbidden,
  SHIGURE.AffineReduction.Test.unitVertex_allowed,
  SHIGURE.AffineReduction.restrictEquiv,
  SHIGURE.AffineReduction.Core.sum_zero,
  SHIGURE.AffineReduction.Core.d1_mem,
  SHIGURE.AffineReduction.Core.allowed_all,
  SHIGURE.AffineReduction.Core.vertices_all,
  SHIGURE.AffineReduction.Core.weight_eq_zero_of_inside,
  SHIGURE.AffineReduction.Core.replay_eq_zero_of_during,
  SHIGURE.AffineReduction.Core.d2_mem,
  SHIGURE.AffineReduction.Test.frozen,
  SHIGURE.AffineReduction.Test.unchanged,
  SHIGURE.AffineReduction.Test.originalLift,
  SHIGURE.AffineReduction.Test.respects_test,
  SHIGURE.AffineReduction.Test.keeps_test,
  SHIGURE.AffineReduction.Test.original_arrow,
  SHIGURE.AffineReduction.Test.inconsistent,
  SHIGURE.AffineReduction.Core.Source.Solutions,
  SHIGURE.AffineReduction.Core.Source.law_relative,
  SHIGURE.AffineReduction.Core.Source.objects,
  SHIGURE.AffineReduction.Core.Source.objects_val
]

end SHIGURE.AxiomAudit.Part4ThickRelative

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThickRelative
