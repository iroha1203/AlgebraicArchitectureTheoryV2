import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonChange
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonCokernel
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonLow
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonProjection
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonTruncation

/-! # Kernel audit for the derived presentation comparison of Appendix C.1 -/

namespace SHIGURE.AxiomAudit.Part4DerivedComparison

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Conormal.cochain,
  SHIGURE.Conormal.derivedMap,
  SHIGURE.Conormal.derivedMap_id,
  SHIGURE.Conormal.derivedMap_comp,
  SHIGURE.Conormal.derivedMap_eq,
  SHIGURE.Conormal.derivedChange,
  SHIGURE.Conormal.derivedChange_natural,
  SHIGURE.Cotangent.quasiIso_of_cokernel,
  SHIGURE.Cotangent.integer_collapse,
  SHIGURE.Cotangent.compareStandard_at_zero,
  SHIGURE.Cotangent.compareStandard_at_one,
  SHIGURE.Cotangent.presentationIso,
  SHIGURE.Cotangent.presentationIso_natural,
  SHIGURE.Cotangent.surjectionIso,
  SHIGURE.Cotangent.compareComponent,
  SHIGURE.Cotangent.compareStandard,
  SHIGURE.Cotangent.compareStandard_zero,
  SHIGURE.Cotangent.compareStandard_one,
  SHIGURE.Cotangent.standard,
  SHIGURE.Cotangent.comparison,
  SHIGURE.Cotangent.standard_support,
  SHIGURE.Cotangent.comparison_at,
  SHIGURE.Cotangent.truncation_quasiIso,
  SHIGURE.Cotangent.standardIso
]

end SHIGURE.AxiomAudit.Part4DerivedComparison

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DerivedComparison
