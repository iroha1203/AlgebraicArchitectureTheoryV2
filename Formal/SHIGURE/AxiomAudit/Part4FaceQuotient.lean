import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientAdditive
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientClasses
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientComparison
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientData
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientDifferential
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientExample
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientLinear
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientObstruction
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientSign
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientTest

/-! # Kernel audit for the full quotient in Theorem 11.8 -/

namespace SHIGURE.AxiomAudit.Part4FaceQuotient

/-- The Section 11.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.FaceQuotient.fromClass,
  SHIGURE.Ariadne.FaceQuotient.fromClass_apply,
  SHIGURE.Ariadne.FaceQuotient.additiveEquiv,
  SHIGURE.Ariadne.FaceQuotient.cycleMap,
  SHIGURE.Ariadne.FaceQuotient.cycle_zero,
  SHIGURE.Ariadne.FaceQuotient.full_sum,
  SHIGURE.Ariadne.FaceQuotient.comparison,
  SHIGURE.Ariadne.FaceQuotient.representative,
  SHIGURE.Ariadne.FaceQuotient.Faces,
  SHIGURE.Ariadne.FaceQuotient.Twice,
  SHIGURE.Ariadne.FaceQuotient.full_image,
  SHIGURE.Ariadne.FaceQuotient.contained,
  SHIGURE.Ariadne.FaceQuotient.induced,
  SHIGURE.Ariadne.FaceQuotient.induced_mk,
  SHIGURE.Ariadne.FaceQuotient.includeCycle,
  SHIGURE.Ariadne.FaceQuotient.includeCycle_surjective,
  SHIGURE.Ariadne.ReferenceExample.face_pair,
  SHIGURE.Ariadne.FaceQuotient.intoCycles,
  SHIGURE.Ariadne.FaceQuotient.intoCycles_val,
  SHIGURE.Ariadne.FaceQuotient.cycleQuotient,
  SHIGURE.Ariadne.FaceQuotient.H2,
  SHIGURE.Ariadne.FaceQuotient.ker_includeCycle,
  SHIGURE.Ariadne.FaceQuotient.linearEquiv,
  SHIGURE.Ariadne.FaceQuotient.linearEquiv_mk,
  SHIGURE.Ariadne.FaceQuotient.agree,
  SHIGURE.Ariadne.FaceQuotient.obstruction,
  SHIGURE.Ariadne.FaceQuotient.signed,
  SHIGURE.Ariadne.FaceQuotient.signed_closed,
  SHIGURE.Ariadne.FaceQuotient.zero_iff
]

end SHIGURE.AxiomAudit.Part4FaceQuotient

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FaceQuotient
