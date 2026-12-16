import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsComparison
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsData
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsEquations
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsIntermediate
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsOrders
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsSupports
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsUnique

/-! # Kernel audit for polynomial laws in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4PolyGridLaws

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolyGrid.forget_xi,
  SHIGURE.PolyGrid.fixed_iff,
  SHIGURE.PolyGrid.localLaws,
  SHIGURE.PolyGrid.local_transport,
  SHIGURE.PolyGrid.laws_iff,
  SHIGURE.PolyGrid.lawRestriction,
  SHIGURE.PolySupport.holds_iff_fppf,
  SHIGURE.PolySupport.satisfies_iff_fppf,
  SHIGURE.PolySupport.Example.everyCell,
  SHIGURE.PolySupport.Example.cell_contrast,
  SHIGURE.PolyGrid.coeff_intermediate,
  SHIGURE.PolyGrid.decl_intermediate,
  SHIGURE.PolyGrid.lawRestriction_equiv,
  SHIGURE.PolyGrid.lawCU,
  SHIGURE.PolyGrid.lawUC,
  SHIGURE.PolyGrid.lawXi,
  SHIGURE.PolyGrid.law_fixed,
  SHIGURE.PolySupport.satisfies_of_iso,
  SHIGURE.PolySupport.satisfies_iff_pieces,
  SHIGURE.PolySupport.satisfies_iff_cells,
  SHIGURE.PolyGrid.markings,
  SHIGURE.PolyGrid.law_unique
]

end SHIGURE.AxiomAudit.Part4PolyGridLaws

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolyGridLaws
