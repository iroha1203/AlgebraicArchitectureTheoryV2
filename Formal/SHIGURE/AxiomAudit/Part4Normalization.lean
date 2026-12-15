import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedAlgebra
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedMap
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedProjective
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedQuotient
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedTor

/-! # Kernel audit for normalization and derived tensor products in Appendix C.3 -/

namespace SHIGURE.AxiomAudit.Part4Normalization

/-- The C.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolynomialResolution.tensorAlgebra,
  SHIGURE.PolynomialResolution.intersection,
  SHIGURE.PolynomialResolution.intersectionComplex,
  SHIGURE.PolynomialResolution.intersection_underlying,
  SHIGURE.PolynomialResolution.intersection_int_zero,
  SHIGURE.PolynomialResolution.intersection_modTwo_nonzero,
  SHIGURE.PolynomialResolution.normalizedMapIso,
  SHIGURE.PolynomialResolution.normalizedRetract,
  SHIGURE.PolynomialResolution.normalized_projective,
  SHIGURE.PolynomialResolution.moduleResolution,
  SHIGURE.PolynomialResolution.quotientComplex,
  SHIGURE.PolynomialResolution.quotientTor,
  SHIGURE.PolynomialResolution.quotientTensorEquiv,
  SHIGURE.PolynomialResolution.quotientZero,
  SHIGURE.PolynomialResolution.intersectionIso,
  SHIGURE.PolynomialResolution.intersectionTor,
  SHIGURE.PolynomialResolution.intersectionFree
]

end SHIGURE.AxiomAudit.Part4Normalization

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Normalization
