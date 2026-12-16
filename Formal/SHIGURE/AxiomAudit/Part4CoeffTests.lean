import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsDetection
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsDomainExample
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEdge
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEquations
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsExample
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsPolynomial
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsProduct
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsTensor

/-! # Kernel audit for geometric coefficient tests in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4CoeffTests

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.CoeffPairs.Nerve.Restriction,
  SHIGURE.CoeffPairs.Nerve.read,
  SHIGURE.CoeffPairs.Nerve.detect,
  SHIGURE.CoeffPairs.Nerve.detect_checked,
  SHIGURE.DomainLaws.Example.original,
  SHIGURE.DomainLaws.Example.onTwoCharts,
  SHIGURE.DomainLaws.Example.tests_contrast,
  SHIGURE.CoeffPairs.Nerve.vertices,
  SHIGURE.CoeffPairs.Nerve.testEdge,
  SHIGURE.CoeffPairs.Nerve.testEdge_pull,
  SHIGURE.CoeffPairs.Nerve.triples,
  SHIGURE.CoeffPairs.Nerve.equations,
  SHIGURE.CoeffPairs.Nerve.equations_iff,
  SHIGURE.CoeffPairs.Nerve.Example.test_contrast,
  SHIGURE.PolyCover.coefficientFamily_valid_iff,
  SHIGURE.PolyCover.coefficientFamily_tests,
  SHIGURE.PolyCover.coefficientFamily_recover,
  SHIGURE.Transition.Family.productEdge,
  SHIGURE.Transition.Family.productTests,
  SHIGURE.Transition.Family.productTests_iff,
  SHIGURE.DomainLaws.coefficientTests,
  SHIGURE.DomainLaws.coefficientTests_iff,
  SHIGURE.DomainLaws.coefficientFamily_tests,
  SHIGURE.DomainLaws.coefficientTests_iff_image,
  SHIGURE.DomainLaws.coefficientFamily_existsUnique
]

end SHIGURE.AxiomAudit.Part4CoeffTests

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CoeffTests
