import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraComparison
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraForms
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraPositive
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraSection
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraZero

/-! # Kernel audit for the polynomial comparison of Appendix C.1 -/

namespace SHIGURE.AxiomAudit.Part4FreeAlgebra

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Cotangent.quasiIso_of_section,
  SHIGURE.Cotangent.quasiIso_of_coordinates,
  SHIGURE.Cotangent.differentialsIso,
  SHIGURE.Cotangent.polynomialIso,
  SHIGURE.Cotangent.countable_comparison,
  SHIGURE.Cotangent.insertHom,
  SHIGURE.Cotangent.insertForms,
  SHIGURE.Cotangent.face_insertForms,
  SHIGURE.Cotangent.last_insertForms,
  SHIGURE.Cotangent.full_exact_of_section,
  SHIGURE.Cotangent.normalized_exact_of_last,
  SHIGURE.Cotangent.freeSection,
  SHIGURE.Cotangent.freeSection_spec,
  SHIGURE.Cotangent.freeSection_ne,
  SHIGURE.Cotangent.insertSection,
  SHIGURE.Cotangent.insertSection_name,
  SHIGURE.Cotangent.evaluate_insert,
  SHIGURE.Cotangent.face_insert,
  SHIGURE.Cotangent.augment_insert,
  SHIGURE.Cotangent.last_insert,
  SHIGURE.Cotangent.differentialProjection,
  SHIGURE.Cotangent.differentialProjection_exact,
  SHIGURE.Cotangent.toDifferentials,
  SHIGURE.Cotangent.toDifferentials_zero,
  SHIGURE.Cotangent.toDifferentials_at_zero
]

end SHIGURE.AxiomAudit.Part4FreeAlgebra

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FreeAlgebra
