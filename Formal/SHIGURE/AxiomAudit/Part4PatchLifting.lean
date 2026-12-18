import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchDerivative
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchEtale
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchEvaluation
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchExistence
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchFreedom
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchHensel
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchLift
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchNilpotent
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchRecover
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchReduced
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSplit
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSubstitution
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSystem

/-! # Kernel audit for the lifting property of Theorem 12.21 -/

namespace SHIGURE.AxiomAudit.Part4PatchLifting

/-- The Theorem 12.21 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SmoothPatch.derivative,
  SHIGURE.SmoothPatch.etale,
  SHIGURE.SmoothPatch.etale_hensel,
  SHIGURE.SmoothPatch.etale_complete,
  SHIGURE.SmoothPatch.eval_variable,
  SHIGURE.SmoothPatch.eval_specialize,
  SHIGURE.SmoothPatch.representatives,
  SHIGURE.SmoothPatch.exists_nilpotent,
  SHIGURE.SmoothPatch.exists_hensel,
  SHIGURE.SmoothPatch.exists_complete,
  SHIGURE.SmoothPatch.Test.diagonal,
  SHIGURE.SmoothPatch.Test.zero_point,
  SHIGURE.SmoothPatch.Test.different_lifts,
  SHIGURE.SmoothPatch.hensel,
  SHIGURE.SmoothPatch.complete,
  SHIGURE.SmoothPatch.root_of_map,
  SHIGURE.SmoothPatch.lift_of_root,
  SHIGURE.SmoothPatch.nilpotent,
  SHIGURE.SmoothPatch.lifted_unit,
  SHIGURE.SmoothPatch.recover,
  SHIGURE.SmoothPatch.reduced_solution,
  SHIGURE.SmoothPatch.reduced_unit,
  SHIGURE.SmoothPatch.free,
  SHIGURE.SmoothPatch.dependent,
  SHIGURE.SmoothPatch.assemble,
  SHIGURE.SmoothPatch.free_assemble,
  SHIGURE.SmoothPatch.dependent_assemble,
  SHIGURE.SmoothPatch.assemble_parts,
  SHIGURE.SmoothPatch.specialize,
  SHIGURE.SmoothPatch.free_X,
  SHIGURE.SmoothPatch.dependent_X,
  SHIGURE.SmoothPatch.scalar,
  SHIGURE.SmoothPatch.system,
  SHIGURE.SmoothPatch.system_apply,
  SHIGURE.SmoothPatch.system_value,
  SHIGURE.SmoothPatch.system_det,
  SHIGURE.SmoothPatch.reduced_det
]

end SHIGURE.AxiomAudit.Part4PatchLifting

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PatchLifting
