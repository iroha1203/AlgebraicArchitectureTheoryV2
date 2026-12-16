import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportLocalExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportPrimitive
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportRestriction
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportWritten

/-! # Kernel audit for supported tensor equations and inclusions in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4TensorSupport

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorSupport.satisfies,
  SHIGURE.TensorSupport.satisfies_iff,
  SHIGURE.TensorSupport.satisfies_reduct,
  SHIGURE.TensorSupport.chart_iff,
  SHIGURE.TensorSupport.local_iff,
  SHIGURE.TensorSupport.global_iff,
  SHIGURE.TensorSupport.comparison,
  SHIGURE.TensorSupport.comparison_map,
  SHIGURE.TensorSupport.isEquivalence,
  SHIGURE.TensorSupport.Example.names,
  SHIGURE.TensorSupport.Example.sig,
  SHIGURE.TensorSupport.Example.both,
  SHIGURE.TensorSupport.Example.base,
  SHIGURE.TensorSupport.Example.source,
  SHIGURE.TensorSupport.Example.coherent,
  SHIGURE.TensorSupport.Example.inc,
  SHIGURE.TensorSupport.Example.model,
  SHIGURE.TensorSupport.Example.relation,
  SHIGURE.TensorSupport.Example.partialDomain,
  SHIGURE.TensorSupport.Example.contrast,
  SHIGURE.TensorSupport.Example.operation,
  SHIGURE.TensorSupport.Example.vanish,
  SHIGURE.TensorSupport.Example.equations,
  SHIGURE.TensorSupport.Example.operation_zero,
  SHIGURE.TensorSupport.Example.equation_holds,
  SHIGURE.TensorSupport.Example.written,
  SHIGURE.TensorSupport.Example.supported_contrast,
  SHIGURE.TensorSupport.Example.family,
  SHIGURE.TensorSupport.Example.criterion,
  SHIGURE.TensorSupport.Example.global_contrast,
  SHIGURE.TensorSupport.Example.local_contrast,
  SHIGURE.TensorSupport.decompose_reduct,
  SHIGURE.TensorSupport.reduct_carrier,
  SHIGURE.TensorSupport.reduct_relation_domain,
  SHIGURE.TensorSupport.reduct_partial_domain,
  SHIGURE.TensorSupport.reduct_value,
  SHIGURE.TensorSupport.reductSelf,
  SHIGURE.TensorSupport.reductComp,
  SHIGURE.TensorSupport.restriction,
  SHIGURE.TensorSupport.restriction_fields,
  SHIGURE.TensorSupport.restrictionIso,
  SHIGURE.TensorSupport.restriction_map,
  SHIGURE.TensorSupport.Written,
  SHIGURE.TensorSupport.liftIso,
  SHIGURE.TensorSupport.reduct,
  SHIGURE.TensorSupport.condition,
  SHIGURE.TensorSupport.test_reduct,
  SHIGURE.TensorSupport.test_whole
]

end SHIGURE.AxiomAudit.Part4TensorSupport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorSupport
