import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.GridCopyComparison
import Formal.SHIGURE.Part4.DoubleDescent.GridCopyData
import Formal.SHIGURE.Part4.DoubleDescent.GridCopyExample
import Formal.SHIGURE.Part4.DoubleDescent.GridCopyIntermediate
import Formal.SHIGURE.Part4.DoubleDescent.GridCopyRestriction

/-! # Kernel audit for finite copying models in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4GridCopy

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafGrid.copyXi,
  SHIGURE.SheafGrid.copy_unique,
  SHIGURE.SheafGrid.copy_fixed,
  SHIGURE.SheafGrid.forget_copyXi,
  SHIGURE.SheafGrid.pull_split,
  SHIGURE.SheafGrid.localSplit,
  SHIGURE.SheafGrid.split_detect,
  SHIGURE.SheafGrid.CopyExample.copied,
  SHIGURE.SheafGrid.CopyExample.contrast,
  SHIGURE.SheafGrid.coeff_intermediate,
  SHIGURE.SheafGrid.decl_intermediate,
  SHIGURE.SheafGrid.split_transport,
  SHIGURE.SheafGrid.copyRestriction,
  SHIGURE.SheafGrid.copy_equiv,
  SHIGURE.SheafGrid.copyCU,
  SHIGURE.SheafGrid.copyUC
]

end SHIGURE.AxiomAudit.Part4GridCopy

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4GridCopy
