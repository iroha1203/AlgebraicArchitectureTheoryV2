import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsData
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsEquations
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsIntermediate
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsOrders
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsSupports
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsUnique

/-! # Kernel audit for supported tensor Laws in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4TensorGridLaws

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorGrid.forget_xi,
  SHIGURE.TensorGrid.fixed_iff,
  SHIGURE.TensorGrid.localLaws,
  SHIGURE.TensorGrid.local_transport,
  SHIGURE.TensorGrid.laws_iff,
  SHIGURE.TensorGrid.lawRestriction,
  SHIGURE.TensorSupport.test_keep,
  SHIGURE.TensorSupport.satisfies_iff_fppf,
  SHIGURE.TensorGrid.Example.cell_contrast,
  SHIGURE.TensorGrid.Example.recovered,
  SHIGURE.TensorGrid.coeff_intermediate,
  SHIGURE.TensorGrid.decl_intermediate,
  SHIGURE.TensorGrid.lawRestriction_equiv,
  SHIGURE.TensorGrid.lawCU,
  SHIGURE.TensorGrid.lawUC,
  SHIGURE.TensorGrid.lawXi,
  SHIGURE.TensorGrid.law_fixed,
  SHIGURE.TensorSupport.satisfies_of_iso,
  SHIGURE.TensorSupport.satisfies_iff_pieces,
  SHIGURE.TensorSupport.satisfies_iff_cells,
  SHIGURE.TensorGrid.markings,
  SHIGURE.TensorGrid.law_unique
]

end SHIGURE.AxiomAudit.Part4TensorGridLaws

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorGridLaws
