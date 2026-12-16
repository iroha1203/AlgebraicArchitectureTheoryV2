import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsCombined
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsExample
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsFamily
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsInclusion
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsIso
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsPull

/-! # Kernel audit for inclusion Laws and tensor equations in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4DomainLaws

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DomainLaws.Example.operation,
  SHIGURE.DomainLaws.Example.vanish,
  SHIGURE.DomainLaws.Example.equations,
  SHIGURE.DomainLaws.Example.operation_zero,
  SHIGURE.DomainLaws.Example.satisfies,
  SHIGURE.DomainLaws.Example.family_contrast,
  SHIGURE.DomainLaws.Example.local_contrast,
  SHIGURE.DomainLaws.Example.recovered_contrast,
  SHIGURE.DomainLaws.Example.source,
  SHIGURE.DomainLaws.Example.coherent,
  SHIGURE.DomainLaws.Example.inc,
  SHIGURE.DomainLaws.Example.model,
  SHIGURE.DomainLaws.Example.relation,
  SHIGURE.DomainLaws.Example.partialDomain,
  SHIGURE.DomainLaws.Example.contrast,
  SHIGURE.DomainLaws.laws,
  SHIGURE.DomainLaws.localLaws,
  SHIGURE.DomainLaws.laws_iff,
  SHIGURE.DomainLaws.laws_of_iso,
  SHIGURE.DomainLaws.localLaws_of_iso,
  SHIGURE.DomainLaws.global_iff,
  SHIGURE.DomainLaws.comparison,
  SHIGURE.DomainLaws.isEquivalence,
  SHIGURE.DomainLaws.zariski,
  SHIGURE.DomainLaws.comparison_map,
  SHIGURE.DomainLaws.At,
  SHIGURE.DomainLaws.arrow,
  SHIGURE.DomainLaws.arrow_mono,
  SHIGURE.DomainLaws.Clause,
  SHIGURE.DomainLaws.Holds,
  SHIGURE.DomainLaws.holds_iff,
  SHIGURE.DomainLaws.holds_iff_factor,
  SHIGURE.DomainLaws.pull_arrow,
  SHIGURE.DomainLaws.arrow_comm,
  SHIGURE.DomainLaws.holds_of_iso,
  SHIGURE.DomainLaws.holds_pullback_iff_factor,
  SHIGURE.DomainLaws.holds_pullback,
  SHIGURE.DomainLaws.holds_iff_cover
]

end SHIGURE.AxiomAudit.Part4DomainLaws

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DomainLaws
