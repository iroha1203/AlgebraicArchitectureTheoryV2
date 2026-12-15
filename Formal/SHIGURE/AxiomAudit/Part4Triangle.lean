import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleArrows
import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleExtend
import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleMain
import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleTransport

/-! # Kernel audit for the cotangent transitivity triangle in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Triangle

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.baseChangeToAbsolute,
  SHIGURE.Transitivity.absoluteToRelative,
  SHIGURE.Transitivity.relativeConnecting,
  SHIGURE.Transitivity.transitivity_mk_distinguished,
  SHIGURE.Transitivity.baseChangeToAbsolute_comp_absoluteToRelative,
  SHIGURE.Transitivity.absoluteToRelative_comp_relativeConnecting,
  SHIGURE.Transitivity.relativeConnecting_comp_baseChangeToAbsolute_shift,
  SHIGURE.Transitivity.transitivity_mod_two,
  SHIGURE.Transitivity.regrade,
  SHIGURE.Transitivity.regradeIso,
  SHIGURE.Transitivity.regrade_shortExact,
  SHIGURE.Transitivity.totalTriangle,
  SHIGURE.Transitivity.transitivityTriangle,
  SHIGURE.Transitivity.transitivity_distinguished,
  SHIGURE.Transitivity.transitivity,
  SHIGURE.Transitivity.transport,
  SHIGURE.Transitivity.transportIso
]

end SHIGURE.AxiomAudit.Part4Triangle

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Triangle
