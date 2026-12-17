import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PathSeamData
import Formal.SHIGURE.Part4.Ariadne.PathSeamGroup
import Formal.SHIGURE.Part4.Ariadne.PathSeamOverlap
import Formal.SHIGURE.Part4.Ariadne.PathSeamRestrict
import Formal.SHIGURE.Part4.Ariadne.PathSeamRigid
import Formal.SHIGURE.Part4.Ariadne.PathSeamTest

/-! # Kernel audit for the local groupoids at empty scope in Example 11.15 -/

namespace SHIGURE.AxiomAudit.Part4PathSeam

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.TwoStep.reference,
  SHIGURE.Ariadne.TwoStep.frozenAt,
  SHIGURE.Ariadne.TwoStep.frozen_iff,
  SHIGURE.Ariadne.TwoStep.Frozen,
  SHIGURE.Ariadne.TwoStep.frozenGroupoid,
  SHIGURE.Ariadne.TwoStep.frozenUnique,
  SHIGURE.Ariadne.TwoStep.seam_comp,
  SHIGURE.Ariadne.TwoStep.seamAut,
  SHIGURE.Ariadne.TwoStep.seam_id,
  SHIGURE.Ariadne.TwoStep.overlap,
  SHIGURE.Ariadne.TwoStep.joint,
  SHIGURE.Ariadne.TwoStep.joint_only,
  SHIGURE.Ariadne.TwoStep.Shared,
  SHIGURE.Ariadne.TwoStep.overlap_zero,
  SHIGURE.Ariadne.TwoStep.sharedUnique,
  SHIGURE.Ariadne.TwoStep.freeArrow,
  SHIGURE.Ariadne.TwoStep.seamHom,
  SHIGURE.Ariadne.TwoStep.inclusion,
  SHIGURE.Ariadne.TwoStep.leg,
  SHIGURE.Ariadne.TwoStep.leg_zero,
  SHIGURE.Ariadne.TwoStep.no_extension,
  SHIGURE.Ariadne.TwoStep.frozen_eq,
  SHIGURE.Ariadne.TwoStep.fixed_middle,
  SHIGURE.Ariadne.TwoStep.edge_id,
  SHIGURE.Ariadne.TwoStep.sideUnique,
  SHIGURE.Ariadne.TwoStep.not_frozen_left
]

end SHIGURE.AxiomAudit.Part4PathSeam

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PathSeam
