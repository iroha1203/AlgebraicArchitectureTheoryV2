import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalDimension
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalHeight
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalQuotient
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalRegular

/-! # Kernel audit for the dimension formula of Lemma C.2 -/

namespace SHIGURE.AxiomAudit.Part4Rational

/-- The C.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.RationalPoint.dimension_sub,
  SHIGURE.RationalPoint.quotient_dimension,
  SHIGURE.RationalPoint.origin,
  SHIGURE.RationalPoint.parameter,
  SHIGURE.RationalPoint.parameter_regular,
  SHIGURE.RationalPoint.origin_contrast,
  SHIGURE.RationalPoint.pointIdeal,
  SHIGURE.RationalPoint.point_prime,
  SHIGURE.RationalPoint.substitute,
  SHIGURE.RationalPoint.partialIdeal,
  SHIGURE.RationalPoint.partial_prime,
  SHIGURE.RationalPoint.partialIdeal_lt,
  SHIGURE.RationalPoint.partialIdeal_le,
  SHIGURE.RationalPoint.card_le_height,
  SHIGURE.RationalPoint.point_height,
  SHIGURE.RationalPoint.local_dimension,
  SHIGURE.RationalPoint.regular_dimension,
  SHIGURE.RationalPoint.dimension_of_nonZeroDivisors,
  SHIGURE.RationalPoint.regular_iff
]

end SHIGURE.AxiomAudit.Part4Rational

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Rational
