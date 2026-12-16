import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveContext
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveData
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveExample
import Formal.SHIGURE.Part4.DoubleDescent.ProductNervePolynomial
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveSheaf
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveTensor
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveTransport

/-! # Kernel audit for dependent products of local transitions in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4ProductNerve

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Family.overlap,
  SHIGURE.Transition.Family.overlap_map,
  SHIGURE.Transition.Family.overlap_fullyFaithful,
  SHIGURE.Transition.Family.chart,
  SHIGURE.Transition.Family.chart_at,
  SHIGURE.Transition.Family.chart_map,
  SHIGURE.Transition.Family.chart_isEquivalence,
  SHIGURE.Inclusion.Nerve.contextFamily,
  SHIGURE.Inclusion.Nerve.contextFamily_equiv,
  SHIGURE.Transition.Family.Raw,
  SHIGURE.Transition.Family.atIndex,
  SHIGURE.Transition.Family.bundle,
  SHIGURE.Transition.Family.valid,
  SHIGURE.Transition.Family.checked,
  SHIGURE.Transition.Family.fullyFaithfulBundle,
  SHIGURE.Transition.Family.bundle_preimage_app,
  SHIGURE.Transition.Family.bundle_isEquivalence,
  SHIGURE.Transition.Family.fullyFaithfulChecked,
  SHIGURE.Transition.Family.checked_preimage_app,
  SHIGURE.Transition.Family.checked_isEquivalence,
  SHIGURE.SheafCover.Example.rows,
  SHIGURE.SheafCover.Example.rows_contrast,
  SHIGURE.PolyCover.coefficientFamily,
  SHIGURE.PolyCover.coefficientFamily_equiv,
  SHIGURE.SheafCover.Nerve.chart_equiv,
  SHIGURE.SheafCover.Nerve.overlapComparison,
  SHIGURE.SheafCover.Nerve.overlap_fullyFaithful,
  SHIGURE.DomainLaws.coefficientFamily,
  SHIGURE.DomainLaws.coefficientFamily_equiv,
  SHIGURE.Transition.Family.transport,
  SHIGURE.Transition.Family.pi_fullyFaithful
]

end SHIGURE.AxiomAudit.Part4ProductNerve

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProductNerve
