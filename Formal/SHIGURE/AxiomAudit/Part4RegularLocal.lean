import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalAffine
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalAvoid
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalBasis
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalBounds
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalCoordinates
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalDomain
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalErase
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalPrime
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalRigidity
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalStep

/-! # Kernel audit for the local dimension criterion of Lemma C.2 -/

namespace SHIGURE.AxiomAudit.Part4RegularLocal

/-- The C.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.RationalPoint.local_generators,
  SHIGURE.RationalPoint.polynomial_local_regular,
  SHIGURE.RationalPoint.injective_of_regular,
  SHIGURE.RationalPoint.exists_avoiding_parameter,
  SHIGURE.RationalPoint.generators_of_parameter,
  SHIGURE.RationalPoint.dimension_le_generators,
  SHIGURE.RationalPoint.cotangent_le_generators,
  SHIGURE.RationalPoint.point_span,
  SHIGURE.RationalPoint.dimension_le_cotangent,
  SHIGURE.RationalPoint.domain_of_dimension_bounds,
  SHIGURE.RationalPoint.domain_of_regular,
  SHIGURE.RationalPoint.erase_generator,
  SHIGURE.RationalPoint.regular_origin_contrast,
  SHIGURE.RationalPoint.origin_quotient_bot,
  SHIGURE.RationalPoint.domain_of_prime_parameter,
  SHIGURE.RationalPoint.injective_of_dimension,
  SHIGURE.RationalPoint.dimension_after_parameter
]

end SHIGURE.AxiomAudit.Part4RegularLocal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4RegularLocal
