import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.IntegrateChoice
import Formal.SHIGURE.Part4.Ariadne.IntegrateCriterion
import Formal.SHIGURE.Part4.Ariadne.IntegrateData
import Formal.SHIGURE.Part4.Ariadne.IntegrateDefect
import Formal.SHIGURE.Part4.Ariadne.IntegrateExample
import Formal.SHIGURE.Part4.Ariadne.IntegrateIndependence
import Formal.SHIGURE.Part4.Ariadne.IntegrateTest

/-! # Kernel audit for choice independence in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Integrate

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Integrate.choose_iff,
  SHIGURE.Ariadne.Integrate.repair_iff,
  SHIGURE.Ariadne.Integrate.reselect_iff,
  SHIGURE.Ariadne.Integrate.strict_iff,
  SHIGURE.Ariadne.Integrate.fixed_face,
  SHIGURE.Ariadne.Integrate.closed_cell,
  SHIGURE.Ariadne.Integrate.conditions,
  SHIGURE.Ariadne.Integrate.defect_iff,
  SHIGURE.Ariadne.ReferenceExample.replace_second,
  SHIGURE.Ariadne.Integrate.independent,
  SHIGURE.Ariadne.Integrate.zero_iff,
  SHIGURE.Ariadne.ReferenceExample.recover_loops
]

end SHIGURE.AxiomAudit.Part4Integrate

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Integrate
