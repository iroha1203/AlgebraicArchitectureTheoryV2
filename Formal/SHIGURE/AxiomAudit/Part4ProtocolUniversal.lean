import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalClassification
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalData
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDual
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDualTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalElimination
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalIdeal
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalKernel
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalOrigin
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomial
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalRead
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTest

/-! # Kernel audit for the universal family and its lifts in Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolUniversal

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Universal.realize_c,
  SHIGURE.Universal.classification,
  SHIGURE.Universal.changes,
  SHIGURE.Universal.action,
  SHIGURE.Universal.S,
  SHIGURE.Universal.y,
  SHIGURE.Universal.P,
  SHIGURE.Universal.f,
  SHIGURE.Universal.f_eq,
  SHIGURE.Universal.signed,
  SHIGURE.Universal.I,
  SHIGURE.Universal.A,
  SHIGURE.Universal.c,
  SHIGURE.Universal.parameter,
  SHIGURE.Universal.Thick,
  SHIGURE.Universal.thickRing,
  SHIGURE.Universal.infinitesimal,
  SHIGURE.Universal.multiple,
  SHIGURE.Universal.thickAlgebra,
  SHIGURE.Universal.reducedAlgebra,
  SHIGURE.Universal.variable_value,
  SHIGURE.Universal.reduce,
  SHIGURE.Universal.Test.alternating_finite,
  SHIGURE.Universal.Test.alternating_empty,
  SHIGURE.Universal.Test.trivial_lift,
  SHIGURE.Universal.Changes,
  SHIGURE.Universal.base,
  SHIGURE.Universal.substitute,
  SHIGURE.Universal.base_X,
  SHIGURE.Universal.substitute_C,
  SHIGURE.Universal.substitute_X,
  SHIGURE.Universal.kills,
  SHIGURE.Universal.eliminate,
  SHIGURE.Universal.eliminate_c,
  SHIGURE.Universal.eliminate_y,
  SHIGURE.Universal.finite_lift,
  SHIGURE.Universal.span,
  SHIGURE.Universal.represented,
  SHIGURE.Universal.operation,
  SHIGURE.Universal.onto,
  SHIGURE.Universal.component,
  SHIGURE.Universal.pure,
  SHIGURE.Universal.injective,
  SHIGURE.Universal.square_zero,
  SHIGURE.Universal.equation,
  SHIGURE.Universal.zeroPoint,
  SHIGURE.Universal.origin,
  SHIGURE.Universal.origin_c,
  SHIGURE.Universal.Lifts,
  SHIGURE.Universal.lift_iff,
  SHIGURE.Universal.restore,
  SHIGURE.Universal.restore_base,
  SHIGURE.Universal.restore_substitute,
  SHIGURE.Universal.polynomial,
  SHIGURE.Universal.polynomial_X,
  SHIGURE.Universal.entries,
  SHIGURE.Universal.entry,
  SHIGURE.Universal.read,
  SHIGURE.Universal.liftPoint,
  SHIGURE.Universal.realize,
  SHIGURE.Universal.Test.zero,
  SHIGURE.Universal.Test.ones,
  SHIGURE.Universal.Test.distinct
]

end SHIGURE.AxiomAudit.Part4ProtocolUniversal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolUniversal
