import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentDerived
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentForms
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentStage
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentTerms

/-! # Kernel audit for the full cotangent complex and Ext of Appendix C.1 -/

namespace SHIGURE.AxiomAudit.Part4Cotangent

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Cotangent.extGroup,
  SHIGURE.Cotangent.derivedHomEquiv,
  SHIGURE.Cotangent.extGroupEquiv,
  SHIGURE.Cotangent.integer_normalization,
  SHIGURE.Cotangent.form,
  SHIGURE.Cotangent.form_zero,
  SHIGURE.Cotangent.basis_eq,
  SHIGURE.Cotangent.form_name_ne,
  SHIGURE.Cotangent.operator_form,
  SHIGURE.Cotangent.first_form,
  SHIGURE.Cotangent.second_form,
  SHIGURE.Cotangent.cochain,
  SHIGURE.Cotangent.cochainXIso,
  SHIGURE.Cotangent.cochain_d,
  SHIGURE.Cotangent.cochain_isZero_of_pos,
  SHIGURE.Cotangent.cochain_projective,
  SHIGURE.Cotangent.cochain_isKProjective,
  SHIGURE.Cotangent.sectionAt,
  SHIGURE.Cotangent.augment_name,
  SHIGURE.Cotangent.augment_section,
  SHIGURE.Cotangent.augment_aeval,
  SHIGURE.Cotangent.generators,
  SHIGURE.Cotangent.presentation,
  SHIGURE.Cotangent.operator,
  SHIGURE.Cotangent.operator_id,
  SHIGURE.Cotangent.operator_comp,
  SHIGURE.Cotangent.forms,
  SHIGURE.Cotangent.forms_free,
  SHIGURE.Cotangent.full,
  SHIGURE.Cotangent.full_projective,
  SHIGURE.Cotangent.coefficient,
  SHIGURE.Cotangent.termEquiv,
  SHIGURE.Cotangent.delta_term
]

end SHIGURE.AxiomAudit.Part4Cotangent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Cotangent
