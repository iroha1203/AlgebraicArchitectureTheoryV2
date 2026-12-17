import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDualExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDualLists
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDualMinimal
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDualSupport

/-! # Kernel audit for the dual comparison of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionDual

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.split_empty,
  SHIGURE.Ariadne.Subdivision.Factor.finset_scope_surjective,
  SHIGURE.Ariadne.Subdivision.Factor.mem_lists_iff,
  SHIGURE.Ariadne.Subdivision.Factor.scope_surjective,
  SHIGURE.Ariadne.Subdivision.Factor.transversal_iff,
  SHIGURE.Ariadne.Subdivision.Factor.minimal_transversal,
  SHIGURE.Ariadne.Subdivision.Factor.minimal_repair,
  SHIGURE.Ariadne.Subdivision.Factor.dual_demand,
  SHIGURE.Ariadne.Subdivision.Factor.dual_support,
  SHIGURE.Ariadne.Subdivision.Factor.dual_witnesses,
  SHIGURE.Ariadne.Subdivision.Factor.dual_family
]

end SHIGURE.AxiomAudit.Part4SubdivisionDual

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionDual
