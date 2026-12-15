import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorAugment
import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorModel

/-! # Kernel audit for the quotient complexes of Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4QuotTor

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DerivedTensor.augment,
  SHIGURE.DerivedTensor.augment_zero,
  SHIGURE.DerivedTensor.augment_homology,
  SHIGURE.DerivedTensor.augment_at_zero,
  SHIGURE.DerivedTensor.coaugment,
  SHIGURE.DerivedTensor.augment_at_succ,
  SHIGURE.DerivedTensor.coaugment_iff,
  SHIGURE.LawIntersection.even,
  SHIGURE.LawIntersection.even_self,
  SHIGURE.LawIntersection.even_zero,
  SHIGURE.LawIntersection.factor,
  SHIGURE.LawIntersection.chains,
  SHIGURE.LawIntersection.derived,
  SHIGURE.LawIntersection.ordinary,
  SHIGURE.LawIntersection.classicalIso,
  SHIGURE.LawIntersection.comparison,
  SHIGURE.LawIntersection.negative,
  SHIGURE.LawIntersection.comparison_iff,
  SHIGURE.LawIntersection.comparison_zero,
  SHIGURE.LawIntersection.zero
]

end SHIGURE.AxiomAudit.Part4QuotTor

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4QuotTor
