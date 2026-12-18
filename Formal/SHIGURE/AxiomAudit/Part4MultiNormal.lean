import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCokernel
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirection
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiEvaluation
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSpace
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSpaceTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiZero

/-! # Kernel audit for the tangent and obstruction spaces of Setting 12.15 -/

namespace SHIGURE.AxiomAudit.Part4MultiNormal

/-- The Setting 12.15 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.same_range,
  SHIGURE.Mixed.comparison,
  SHIGURE.Mixed.classOf,
  SHIGURE.Mixed.comparison_apply,
  SHIGURE.Mixed.extOne,
  SHIGURE.Mixed.jacobian_apply,
  SHIGURE.Mixed.center_eval,
  SHIGURE.Mixed.center_zero,
  SHIGURE.Mixed.read,
  SHIGURE.Mixed.read_ext,
  SHIGURE.Mixed.center,
  SHIGURE.Mixed.Ambient,
  SHIGURE.Mixed.Functional,
  SHIGURE.Mixed.frame,
  SHIGURE.Mixed.jacobian,
  SHIGURE.Mixed.jacobian_eq,
  SHIGURE.Mixed.Tangent,
  SHIGURE.Mixed.Obstruction,
  SHIGURE.Mixed.Test.origin,
  SHIGURE.Mixed.Test.coordinate,
  SHIGURE.Mixed.Test.coordinate_apply,
  SHIGURE.Mixed.Test.unit_not_tangent,
  SHIGURE.Mixed.Test.killed,
  SHIGURE.Mixed.tangent_iff,
  SHIGURE.Mixed.class_zero
]

end SHIGURE.AxiomAudit.Part4MultiNormal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiNormal
