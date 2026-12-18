import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawLine
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawRing
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawTangent
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawTest

/-! # Kernel audit for the quotient and tangent map of Proposition 12.23 -/

namespace SHIGURE.AxiomAudit.Part4AxisLawPoint

/-- The Proposition 12.23 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AxisLaw.Line,
  SHIGURE.AxisLaw.along,
  SHIGURE.AxisLaw.along_X,
  SHIGURE.AxisLaw.line,
  SHIGURE.AxisLaw.compare,
  SHIGURE.AxisLaw.old,
  SHIGURE.AxisLaw.old_zero,
  SHIGURE.AxisLaw.based,
  SHIGURE.AxisLaw.verticalPoint,
  SHIGURE.AxisLaw.lost,
  SHIGURE.AxisLaw.quotientEquiv,
  SHIGURE.AxisLaw.quotientEquiv_comp_mkₐ,
  SHIGURE.AxisLaw.Plane,
  SHIGURE.AxisLaw.coordinate,
  SHIGURE.AxisLaw.impose,
  SHIGURE.AxisLaw.first,
  SHIGURE.AxisLaw.second,
  SHIGURE.AxisLaw.ext,
  SHIGURE.AxisLaw.allDirections,
  SHIGURE.AxisLaw.plane,
  SHIGURE.AxisLaw.plane_apply,
  SHIGURE.AxisLaw.horizontal,
  SHIGURE.AxisLaw.horizontal_apply,
  SHIGURE.AxisLaw.comparison,
  SHIGURE.AxisLaw.missing,
  SHIGURE.AxisLaw.Test.directions
]

end SHIGURE.AxiomAudit.Part4AxisLawPoint

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AxisLawPoint
