import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportComparison
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportExample
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportLocalExample
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportRestriction
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportScalar
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportWritten

/-! # Kernel audit for supported polynomial Laws in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4PolySupport

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolySupport.satisfies,
  SHIGURE.PolySupport.satisfies_iff,
  SHIGURE.PolySupport.satisfies_reduct,
  SHIGURE.PolySupport.chart_iff,
  SHIGURE.PolySupport.local_iff,
  SHIGURE.PolySupport.global_iff,
  SHIGURE.PolySupport.comparison,
  SHIGURE.PolySupport.comparison_map,
  SHIGURE.PolySupport.isEquivalence,
  SHIGURE.PolySupport.Example.names,
  SHIGURE.PolySupport.Example.state,
  SHIGURE.PolySupport.Example.model,
  SHIGURE.PolySupport.Example.coeff,
  SHIGURE.PolySupport.Example.written,
  SHIGURE.PolySupport.Example.unit_scalar,
  SHIGURE.PolySupport.Example.contrast,
  SHIGURE.PolySupport.Example.family,
  SHIGURE.PolySupport.Example.criterion,
  SHIGURE.PolySupport.Example.global_contrast,
  SHIGURE.PolySupport.Example.local_contrast,
  SHIGURE.PolySupport.reduct_self,
  SHIGURE.PolySupport.reduct_comp,
  SHIGURE.PolySupport.restriction,
  SHIGURE.PolySupport.restriction_fields,
  SHIGURE.PolySupport.restriction_map,
  SHIGURE.PolySupport.Example.withScalar,
  SHIGURE.PolySupport.Example.scalar_contrast,
  SHIGURE.PolySupport.Written,
  SHIGURE.PolySupport.reduct,
  SHIGURE.PolySupport.decompose_reduct,
  SHIGURE.PolySupport.liftIso,
  SHIGURE.PolySupport.Holds,
  SHIGURE.PolySupport.holds_of_iso,
  SHIGURE.PolySupport.condition,
  SHIGURE.PolySupport.test_whole
]

end SHIGURE.AxiomAudit.Part4PolySupport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolySupport
