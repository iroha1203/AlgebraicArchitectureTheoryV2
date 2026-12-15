import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotAmbient
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotBase
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotExample
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotIdeal
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotSquare

/-! # Kernel audit for the quotient comparisons of Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4ExtendQuot

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LawIntersection.ambientIso,
  SHIGURE.LawIntersection.ambientIso_pure,
  SHIGURE.LawIntersection.quotient_square,
  SHIGURE.LawIntersection.imageIdeal,
  SHIGURE.LawIntersection.factorIso,
  SHIGURE.LawIntersection.factorIso_pure,
  SHIGURE.LawIntersection.sumIso,
  SHIGURE.LawIntersection.sumIso_pure,
  SHIGURE.LawIntersection.rational_unit,
  SHIGURE.LawIntersection.idealIso,
  SHIGURE.LawIntersection.idealIso_comm,
  SHIGURE.LawIntersection.idealSequenceIso,
  SHIGURE.LawIntersection.idealIso_pure,
  SHIGURE.LawIntersection.leftIso,
  SHIGURE.LawIntersection.leftIso_comm,
  SHIGURE.LawIntersection.ordinary_mk,
  SHIGURE.LawIntersection.ordinary_change
]

end SHIGURE.AxiomAudit.Part4ExtendQuot

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ExtendQuot
