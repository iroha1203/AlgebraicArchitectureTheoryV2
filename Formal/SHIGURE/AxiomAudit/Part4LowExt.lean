import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtClass
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtOne
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtQuotient
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtVanishing
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtZero

/-! # Kernel audit for the low-degree Ext formulas of Lemma C.1 -/

namespace SHIGURE.AxiomAudit.Part4LowExt

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Cotangent.componentEquiv,
  SHIGURE.Cotangent.componentEquiv_d,
  SHIGURE.Cotangent.componentEquiv_closed,
  SHIGURE.Cotangent.extClass,
  SHIGURE.Cotangent.extClass_add,
  SHIGURE.Cotangent.extClass_surjective,
  SHIGURE.Cotangent.square_ext_zero_iff,
  SHIGURE.Cotangent.cube_ext_zero,
  SHIGURE.Cotangent.integer_ext_contrast,
  SHIGURE.Cotangent.oneClass,
  SHIGURE.Cotangent.oneClass_surjective,
  SHIGURE.Cotangent.oneClass_zero_iff,
  SHIGURE.Cotangent.oneClass_ker,
  SHIGURE.Cotangent.standardExtOne,
  SHIGURE.Cotangent.standardExtOne_apply,
  SHIGURE.Cotangent.toExtOne,
  SHIGURE.Cotangent.extOne,
  SHIGURE.Cotangent.toExtOne_natural,
  SHIGURE.Cotangent.coefficients,
  SHIGURE.Cotangent.specifiedExt,
  SHIGURE.Cotangent.specifiedExt_eq,
  SHIGURE.Cotangent.specifiedExt_zero_iff,
  SHIGURE.Cotangent.extClass_zero_iff,
  SHIGURE.Cotangent.extClass_one_iff,
  SHIGURE.Cotangent.mem_dual_ker_iff_closed,
  SHIGURE.Cotangent.extZeroKernel,
  SHIGURE.Cotangent.extZeroKernel_symm_apply,
  SHIGURE.Cotangent.extZeroDerivation,
  SHIGURE.Cotangent.extZeroDerivation_symm_apply,
  SHIGURE.Cotangent.extZero
]

end SHIGURE.AxiomAudit.Part4LowExt

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LowExt
