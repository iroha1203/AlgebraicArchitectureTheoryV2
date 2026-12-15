import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossCover
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossDelta
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossFlat
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossIso
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossRange
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossSufficient
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossTensor

/-! # Kernel audit for the intersection quotient of Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4Cross

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DerivedTensor.coverSequence,
  SHIGURE.DerivedTensor.coverSequence_exact,
  SHIGURE.DerivedTensor.coverSequence_flat,
  SHIGURE.DerivedTensor.delta_injective,
  SHIGURE.DerivedTensor.connecting_injective,
  SHIGURE.LawIntersection.two,
  SHIGURE.LawIntersection.commonTwo,
  SHIGURE.LawIntersection.two_four,
  SHIGURE.LawIntersection.two_nonzero,
  SHIGURE.LawIntersection.two_comparisons,
  SHIGURE.DerivedTensor.tor_flat_first,
  SHIGURE.LawIntersection.firstMap,
  SHIGURE.LawIntersection.firstMap_injective,
  SHIGURE.LawIntersection.firstMap_range,
  SHIGURE.LawIntersection.first,
  SHIGURE.LawIntersection.first_symm_mk,
  SHIGURE.LawIntersection.toTensor_range,
  SHIGURE.LawIntersection.comparison_of_flat,
  SHIGURE.LawIntersection.comparison_of_regular,
  SHIGURE.LawIntersection.productInside,
  SHIGURE.LawIntersection.excess,
  SHIGURE.LawIntersection.toTensor,
  SHIGURE.LawIntersection.includeTensor,
  SHIGURE.LawIntersection.toTensor_ker,
  SHIGURE.LawIntersection.idealSequence,
  SHIGURE.LawIntersection.idealSequence_exact
]

end SHIGURE.AxiomAudit.Part4Cross

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Cross
