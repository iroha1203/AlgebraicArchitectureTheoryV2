import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientBase
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientCriterion
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientDrop
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientMap
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientParameter
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientSquare

/-! # Kernel audit for the quotient criterion of Lemma C.2 -/

namespace SHIGURE.AxiomAudit.Part4RegularQuotient

/-- The C.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.RationalPoint.regular_of_square_iff,
  SHIGURE.RationalPoint.regular_quotient_iff,
  SHIGURE.RationalPoint.intersection_span_singleton,
  SHIGURE.RationalPoint.intersection_drop,
  SHIGURE.RationalPoint.reduced_origin_regular,
  SHIGURE.RationalPoint.square_origin_failure,
  SHIGURE.RationalPoint.thickened_origin_not_regular,
  SHIGURE.RationalPoint.comap_maximal,
  SHIGURE.RationalPoint.kernel_le_maximal,
  SHIGURE.RationalPoint.map_maximal,
  SHIGURE.RationalPoint.intersection_iff,
  SHIGURE.RationalPoint.parameter_dimensions,
  SHIGURE.RationalPoint.cotangent_le_of_square
]

end SHIGURE.AxiomAudit.Part4RegularQuotient

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4RegularQuotient
