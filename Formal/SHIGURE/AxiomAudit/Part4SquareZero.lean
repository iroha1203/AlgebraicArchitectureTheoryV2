import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareClass
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareCorrection
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareDescent
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareKernel
import Formal.SHIGURE.Part4.HomologicalFoundations.SquarePoint
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareTorsor

/-! # Kernel audit for square-zero residuals in C.1 and Theorem 12.2 -/

namespace SHIGURE.AxiomAudit.Part4SquareZero

/-- The C.1 and Theorem 12.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SquareZero.residual_mk,
  SHIGURE.SquareZero.residual_comp,
  SHIGURE.SquareZero.class_eq,
  SHIGURE.SquareZero.specified,
  SHIGURE.SquareZero.specified_eq,
  SHIGURE.SquareZero.specified_natural,
  SHIGURE.SquareZero.specified_zero_iff,
  SHIGURE.SquareZero.correct,
  SHIGURE.SquareZero.correct_X,
  SHIGURE.SquareZero.correct_sub_basis,
  SHIGURE.SquareZero.correct_sub,
  SHIGURE.SquareZero.correct_residual,
  SHIGURE.SquareZero.ambient,
  SHIGURE.SquareZero.ambient_X,
  SHIGURE.SquareZero.ker_le_of_residual_zero,
  SHIGURE.SquareZero.descend,
  SHIGURE.SquareZero.descend_apply,
  SHIGURE.SquareZero.induced,
  SHIGURE.SquareZero.induced_zero,
  SHIGURE.SquareZero.modTwo,
  SHIGURE.SquareZero.four,
  SHIGURE.SquareZero.four_square,
  SHIGURE.SquareZero.base_lifts,
  SHIGURE.SquareZero.field_no_lift,
  SHIGURE.SquareZero.base_class_zero,
  SHIGURE.SquareZero.field_class_ne,
  SHIGURE.SquareZero.contrasting_classes,
  SHIGURE.SquareZero.mk_injective,
  SHIGURE.SquareZero.kernelEquiv,
  SHIGURE.SquareZero.includeCoeff,
  SHIGURE.SquareZero.includeCoeff_mk,
  SHIGURE.SquareZero.includeCoeff_injective,
  SHIGURE.SquareZero.reduce_coeff,
  SHIGURE.SquareZero.coeff_mul,
  SHIGURE.SquareZero.includeCoeff_smul,
  SHIGURE.SquareZero.Lift,
  SHIGURE.SquareZero.atPoint,
  SHIGURE.SquareZero.atPoint_eq,
  SHIGURE.SquareZero.atPoint_zero_iff,
  SHIGURE.SquareZero.quotientGenerators,
  SHIGURE.SquareZero.quotientGenerators_ker,
  SHIGURE.SquareZero.includeCoeff_lift_smul,
  SHIGURE.SquareZero.difference,
  SHIGURE.SquareZero.includeCoeff_difference,
  SHIGURE.SquareZero.translate,
  SHIGURE.SquareZero.translate_apply,
  SHIGURE.SquareZero.liftTorsor,
  SHIGURE.SquareZero.lift_torsor
]

end SHIGURE.AxiomAudit.Part4SquareZero

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SquareZero
