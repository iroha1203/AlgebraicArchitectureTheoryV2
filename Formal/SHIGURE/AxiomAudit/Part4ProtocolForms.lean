import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAbsoluteBasis
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeIso
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeSignTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeSquare
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeTerms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDegrees
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFormMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFormTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTwoTerms

/-! # Kernel audit for the absolute differentials and their cone in Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolForms

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Universal.generators,
  SHIGURE.Universal.relation_zero,
  SHIGURE.Universal.toAbsolute,
  SHIGURE.Universal.absoluteBasis,
  SHIGURE.Universal.absoluteBasis_apply,
  SHIGURE.Universal.coneIso,
  SHIGURE.Universal.coneIso_hom_f_minus_one,
  SHIGURE.Universal.coneIso_hom_f_zero,
  SHIGURE.Universal.derivedCone,
  SHIGURE.Universal.SingleCone.minusOne,
  SHIGURE.Universal.SingleCone.zero,
  SHIGURE.Universal.SingleCone.square,
  SHIGURE.Universal.Test.parameter_sign,
  SHIGURE.Universal.Test.change_sign,
  SHIGURE.Universal.Test.sign_matters,
  SHIGURE.Universal.absoluteMap,
  SHIGURE.Universal.sourceIso,
  SHIGURE.Universal.targetIso,
  SHIGURE.Universal.form_square,
  SHIGURE.Universal.SingleCone.atZero,
  SHIGURE.Universal.SingleCone.cone,
  SHIGURE.Universal.SingleCone.outside,
  SHIGURE.Universal.SingleCone.left,
  SHIGURE.Universal.SingleCone.right,
  SHIGURE.Universal.SingleCone.right_hom,
  SHIGURE.Universal.relationsIso,
  SHIGURE.Universal.changesIso,
  SHIGURE.Universal.K_d,
  SHIGURE.Universal.K_zero,
  SHIGURE.Universal.formMap,
  SHIGURE.Universal.dy,
  SHIGURE.Universal.dc,
  SHIGURE.Universal.dy_apply,
  SHIGURE.Universal.dc_apply,
  SHIGURE.Universal.parameter_forms,
  SHIGURE.Universal.forms_b,
  SHIGURE.Universal.Test.form_signs,
  SHIGURE.Universal.Test.form_ne,
  SHIGURE.Universal.TwoTerms.atDegree,
  SHIGURE.Universal.TwoTerms.iso
]

end SHIGURE.AxiomAudit.Part4ProtocolForms

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolForms
