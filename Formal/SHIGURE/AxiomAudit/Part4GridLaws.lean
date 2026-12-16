import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsComparison
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsData
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsDetection
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsExample
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsForget
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsLift
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsOrders
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsUnique

/-! # Kernel audit for supported Laws on both orders of Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4GridLaws

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafGrid.forget_xi,
  SHIGURE.SheafGrid.fixed_iff,
  SHIGURE.SheafGrid.localLaws,
  SHIGURE.SheafGrid.local_transport,
  SHIGURE.SheafGrid.open_iff,
  SHIGURE.SheafGrid.pieces_iff,
  SHIGURE.SheafGrid.laws_iff,
  SHIGURE.SheafGrid.lawRestriction,
  SHIGURE.SheafGrid.LawExample.contrast,
  SHIGURE.Reconstruction.checked_descend,
  SHIGURE.Reconstruction.checked_xi,
  SHIGURE.Reconstruction.checked_trivialization,
  SHIGURE.Reconstruction.checked,
  SHIGURE.SheafGrid.lawRestriction_equiv,
  SHIGURE.SheafGrid.named_equiv,
  SHIGURE.SheafGrid.lawCU,
  SHIGURE.SheafGrid.lawUC,
  SHIGURE.SheafGrid.lawXi,
  SHIGURE.SheafGrid.law_fixed,
  SHIGURE.SheafGrid.markings,
  SHIGURE.SheafGrid.law_unique
]

end SHIGURE.AxiomAudit.Part4GridLaws

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4GridLaws
