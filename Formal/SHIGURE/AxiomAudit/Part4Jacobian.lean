import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianAmbient
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianCriterion
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianDifferential
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianPolynomial
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianResidue
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianTensor

/-! # Kernel audit for the local Jacobian comparison of Lemma C.2 -/

namespace SHIGURE.AxiomAudit.Part4Jacobian

/-- The C.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.RationalPoint.polynomial_local_properties,
  SHIGURE.RationalPoint.jacobian_zero_iff,
  SHIGURE.RationalPoint.jacobian_iff,
  SHIGURE.RationalPoint.formallySmooth_iff_regular,
  SHIGURE.RationalPoint.rational_injective,
  SHIGURE.RationalPoint.differential_zero_iff,
  SHIGURE.RationalPoint.smooth_origin,
  SHIGURE.RationalPoint.nonsmooth_thickening,
  SHIGURE.RationalPoint.polynomial_quotient_iff,
  SHIGURE.RationalPoint.residue_bijective,
  SHIGURE.RationalPoint.local_evaluation,
  SHIGURE.RationalPoint.exists_one_tmul,
  SHIGURE.RationalPoint.one_tmul_relation_zero
]

end SHIGURE.AxiomAudit.Part4Jacobian

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Jacobian
