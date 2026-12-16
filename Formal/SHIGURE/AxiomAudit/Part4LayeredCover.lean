import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverExamples
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverPolynomial
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTensor
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTests
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTransport

/-! # Kernel audit for tensor and polynomial conditions in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4LayeredCover

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.CoeffPairs.Nerve.includePairs_equiv,
  SHIGURE.CoeffPairs.Nerve.flatten_equiv,
  SHIGURE.DomainLaws.Example.nerve_contrast,
  SHIGURE.PolyCover.Example.nerve_contrast,
  SHIGURE.PolyCover.nerve,
  SHIGURE.PolyCover.localLaws_of_iso,
  SHIGURE.PolyCover.nerve_of_iso,
  SHIGURE.PolyCover.nerveComparison,
  SHIGURE.PolyCover.nerveComparison_map,
  SHIGURE.PolyCover.nerveEquiv,
  SHIGURE.PolyCover.nerveZariski,
  SHIGURE.DomainLaws.nerve,
  SHIGURE.DomainLaws.nerve_of_iso,
  SHIGURE.DomainLaws.nerveComparison,
  SHIGURE.DomainLaws.nerveComparison_map,
  SHIGURE.DomainLaws.nerveEquiv,
  SHIGURE.DomainLaws.nerveZariski,
  SHIGURE.CoeffPairs.Nerve.checked,
  SHIGURE.CoeffPairs.Nerve.checked_iff,
  SHIGURE.CoeffPairs.Nerve.both,
  SHIGURE.CoeffPairs.Nerve.both_iff,
  SHIGURE.CoeffPairs.Nerve.includePairs,
  SHIGURE.CoeffPairs.Nerve.includePairs_map,
  SHIGURE.CoeffPairs.Nerve.flatten,
  SHIGURE.CoeffPairs.Nerve.flatten_map,
  SHIGURE.CoeffPairs.Nerve.checked_of_iso,
  SHIGURE.CoeffPairs.Nerve.both_of_iso
]

end SHIGURE.AxiomAudit.Part4LayeredCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LayeredCover
