import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ForgetLiftAut
import Formal.SHIGURE.Part4.DeformationsObstructions.ForgetLiftDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.ForgetLiftFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.ForgetLiftSign

/-! # Kernel audit for the groupoid of lifts in Setting 12.1 -/

namespace SHIGURE.AxiomAudit.Part4ForgetLift

/-- The Setting 12.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Unmarked.mem_ker_mapAut_iff,
  SHIGURE.Unmarked.autEquiv,
  SHIGURE.Unmarked.autEquiv_apply_hom,
  SHIGURE.Unmarked.autEquiv_symm_apply_hom_fst,
  SHIGURE.Unmarked.DiagramLifts,
  SHIGURE.Unmarked.forgetPoints,
  SHIGURE.Unmarked.forgetPoints_obj_fst,
  SHIGURE.Unmarked.forgetPoints_obj_iso,
  SHIGURE.Unmarked.diagramArrows,
  SHIGURE.Unmarked.Lifts,
  SHIGURE.Unmarked.Strict,
  SHIGURE.Unmarked.forget,
  SHIGURE.Unmarked.arrows,
  SHIGURE.Unmarked.not_full,
  SHIGURE.Unmarked.objects,
  SHIGURE.Unmarked.objects_apply,
  SHIGURE.Unmarked.scalar,
  SHIGURE.Unmarked.line,
  SHIGURE.Unmarked.sign,
  SHIGURE.Unmarked.sign_ne,
  SHIGURE.Unmarked.sign_reduce,
  SHIGURE.Unmarked.line_not_full
]

end SHIGURE.AxiomAudit.Part4ForgetLift

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ForgetLift
