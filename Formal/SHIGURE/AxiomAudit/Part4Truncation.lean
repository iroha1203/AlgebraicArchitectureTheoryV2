import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedComplex
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedDifferential
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedExact
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedFace
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedLift
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedSquare
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedSurjection

/-! # Kernel audit for the degree-one truncation of Appendix C.1 -/

namespace SHIGURE.AxiomAudit.Part4Truncation

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Cotangent.toRelation_d_two,
  SHIGURE.Cotangent.zeroEquiv,
  SHIGURE.Cotangent.quotientD,
  SHIGURE.Cotangent.quotientD_compare,
  SHIGURE.Cotangent.toRelation_exact,
  SHIGURE.Cotangent.firstQuotient,
  SHIGURE.Cotangent.quotientEquiv,
  SHIGURE.Cotangent.quotientEquiv_mk,
  SHIGURE.Cotangent.integer_relation_ne,
  SHIGURE.Cotangent.integer_relation_kernel,
  SHIGURE.Cotangent.face,
  SHIGURE.Cotangent.polyFace,
  SHIGURE.Cotangent.face_form,
  SHIGURE.Cotangent.difference,
  SHIGURE.Cotangent.difference_form,
  SHIGURE.Cotangent.toRelation,
  SHIGURE.Cotangent.toRelation_d,
  SHIGURE.Cotangent.form_sub,
  SHIGURE.Cotangent.normalized_form_lift,
  SHIGURE.Cotangent.square_preimage,
  SHIGURE.Cotangent.normalized_form,
  SHIGURE.Cotangent.toRelation_surjective,
  SHIGURE.Cotangent.form_boundary
]

end SHIGURE.AxiomAudit.Part4Truncation

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Truncation
