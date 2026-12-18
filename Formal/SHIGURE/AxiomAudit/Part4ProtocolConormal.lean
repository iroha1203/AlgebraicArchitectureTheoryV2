import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAgreement
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAgreementTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAmbient
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalBasis
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalCoefficient
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConormal
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConormalTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalCorrection
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDifferential
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalExtraction
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFull
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFunctionals
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalInverse
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalLinear
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalQuotient
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalResidualTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalSquare
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalVariables

/-! # Kernel audit for the conormal basis and obstruction class in Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolConormal

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Universal.rowsIso,
  SHIGURE.Universal.rows_apply,
  SHIGURE.Universal.agreement,
  SHIGURE.Universal.agrees,
  SHIGURE.Universal.Test.full_nonzero,
  SHIGURE.Universal.Test.primitive_nonzero,
  SHIGURE.Universal.Test.full_zero,
  SHIGURE.Universal.originAlgebra,
  SHIGURE.Universal.E,
  SHIGURE.Universal.square,
  SHIGURE.Universal.ambient,
  SHIGURE.Universal.residual,
  SHIGURE.Universal.independent,
  SHIGURE.Universal.conormalBasis,
  SHIGURE.Universal.basis_apply,
  SHIGURE.Universal.integer,
  SHIGURE.Universal.recover_integer,
  SHIGURE.Universal.coefficient,
  SHIGURE.Universal.coefficient_apply,
  SHIGURE.Universal.G,
  SHIGURE.Universal.generated,
  SHIGURE.Universal.relationAt,
  SHIGURE.Universal.classAt,
  SHIGURE.Universal.classAt_eq,
  SHIGURE.Universal.spanning,
  SHIGURE.Universal.coordinate,
  SHIGURE.Universal.coordinate_mk,
  SHIGURE.Universal.Test.consecutive,
  SHIGURE.Universal.Test.separate,
  SHIGURE.Universal.correction,
  SHIGURE.Universal.obstructionIso,
  SHIGURE.Universal.specified,
  SHIGURE.Universal.formModule,
  SHIGURE.Universal.differential_at,
  SHIGURE.Universal.differential,
  SHIGURE.Universal.scalar,
  SHIGURE.Universal.extract,
  SHIGURE.Universal.extract_class,
  SHIGURE.Universal.family,
  SHIGURE.Universal.line,
  SHIGURE.Universal.fullIso,
  SHIGURE.Universal.full_apply,
  SHIGURE.Universal.values,
  SHIGURE.Universal.values_apply,
  SHIGURE.Universal.values_residual,
  SHIGURE.Universal.old_parameters,
  SHIGURE.Universal.adapted,
  SHIGURE.Universal.constant,
  SHIGURE.Universal.linear,
  SHIGURE.Universal.linear_mul,
  SHIGURE.Universal.signedQuotient,
  SHIGURE.Universal.signedQuotient_apply,
  SHIGURE.Universal.Test.zero_residual,
  SHIGURE.Universal.Test.nonzero_residual,
  SHIGURE.Universal.linear_smul,
  SHIGURE.Universal.linear_zero,
  SHIGURE.Universal.Q,
  SHIGURE.Universal.newParameters,
  SHIGURE.Universal.rewriteIn,
  SHIGURE.Universal.newParameters_X,
  SHIGURE.Universal.rewrite_C,
  SHIGURE.Universal.rewrite_X,
  SHIGURE.Universal.rewrite_f,
  SHIGURE.Universal.oldChanges,
  SHIGURE.Universal.rewriteOut,
  SHIGURE.Universal.oldChanges_X,
  SHIGURE.Universal.rewriteOut_C,
  SHIGURE.Universal.rewriteOut_X
]

end SHIGURE.AxiomAudit.Part4ProtocolConormal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolConormal
