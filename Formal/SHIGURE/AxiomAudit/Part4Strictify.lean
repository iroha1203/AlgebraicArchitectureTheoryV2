import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.StrictifyAgreement
import Formal.SHIGURE.Part4.Ariadne.StrictifyData
import Formal.SHIGURE.Part4.Ariadne.StrictifyDescent
import Formal.SHIGURE.Part4.Ariadne.StrictifyExample
import Formal.SHIGURE.Part4.Ariadne.StrictifyGauge
import Formal.SHIGURE.Part4.Ariadne.StrictifyNecessary
import Formal.SHIGURE.Part4.Ariadne.StrictifyTest

/-! # Kernel audit for triple cocycles in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Strictify

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Strictify.Family.aligned,
  SHIGURE.Ariadne.Strictify.Family.alignment,
  SHIGURE.Ariadne.Strictify.Family.triangle,
  SHIGURE.Ariadne.Strictify.Family.strict,
  SHIGURE.Ariadne.Strictify.Family.triangle_app,
  SHIGURE.Ariadne.Strictify.Family,
  SHIGURE.Ariadne.Strictify.Family.entry,
  SHIGURE.Ariadne.Strictify.Family.entry_spec,
  SHIGURE.Ariadne.Strictify.Family.Cocycle,
  SHIGURE.Ariadne.Strictify.Family.effective,
  SHIGURE.Ariadne.Strictify.Family.finite_iff,
  SHIGURE.Ariadne.ReferenceExample.three_cover,
  SHIGURE.Ariadne.ReferenceExample.threeLinks,
  SHIGURE.Ariadne.ReferenceExample.three_iff,
  SHIGURE.Ariadne.ReferenceExample.three_good,
  SHIGURE.Ariadne.ReferenceExample.three_bad,
  SHIGURE.Ariadne.Strictify.Family.gauge,
  SHIGURE.Ariadne.Strictify.Family.gauge_eq,
  SHIGURE.Ariadne.Strictify.Family.necessary,
  SHIGURE.Ariadne.ReferenceExample.three_global_iff
]

end SHIGURE.AxiomAudit.Part4Strictify

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Strictify
