import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.VisibleActual
import Formal.SHIGURE.Part4.Ariadne.VisibleCompression
import Formal.SHIGURE.Part4.Ariadne.VisibleData
import Formal.SHIGURE.Part4.Ariadne.VisibleExample
import Formal.SHIGURE.Part4.Ariadne.VisibleHidden
import Formal.SHIGURE.Part4.Ariadne.VisibleRepair
import Formal.SHIGURE.Part4.Ariadne.VisibleRows
import Formal.SHIGURE.Part4.Ariadne.VisibleTest

/-! # Kernel audit for public data and all solutions in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Visible

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Visible.chart_presentation,
  SHIGURE.Ariadne.Visible.operator,
  SHIGURE.Ariadne.Visible.inconsistent,
  SHIGURE.Ariadne.Visible.compress,
  SHIGURE.Ariadne.Visible.presentation,
  SHIGURE.Ariadne.Visible.values,
  SHIGURE.Ariadne.Visible.hidden,
  SHIGURE.Ariadne.Visible.Data,
  SHIGURE.Ariadne.Visible.split,
  SHIGURE.Ariadne.ReferenceExample.prescribed_iff,
  SHIGURE.Ariadne.ReferenceExample.no_permission,
  SHIGURE.Ariadne.ReferenceExample.hiddenLayout,
  SHIGURE.Ariadne.ReferenceExample.hiddenChart,
  SHIGURE.Ariadne.ReferenceExample.hidden_cover,
  SHIGURE.Ariadne.ReferenceExample.hidden_public_eq,
  SHIGURE.Ariadne.ReferenceExample.hiddenPoint,
  SHIGURE.Ariadne.ReferenceExample.hidden_op,
  SHIGURE.Ariadne.ReferenceExample.hidden_kernel_iff,
  SHIGURE.Ariadne.ReferenceExample.hidden_distinct,
  SHIGURE.Ariadne.Visible.repairSplit,
  SHIGURE.Ariadne.Visible.nonempty_repair_iff,
  SHIGURE.Ariadne.Visible.recover_point,
  SHIGURE.Ariadne.Visible.recover_public,
  SHIGURE.Ariadne.Visible.fiberEquiv,
  SHIGURE.Ariadne.Visible.count,
  SHIGURE.Ariadne.Visible.rowBasis,
  SHIGURE.Ariadne.Visible.row,
  SHIGURE.Ariadne.Visible.count_le,
  SHIGURE.Ariadne.Visible.independent_subspace,
  SHIGURE.Ariadne.Visible.independent,
  SHIGURE.Ariadne.Visible.rows_iff,
  SHIGURE.Ariadne.ReferenceExample.fixed_inconsistent,
  SHIGURE.Ariadne.ReferenceExample.hidden_exists
]

end SHIGURE.AxiomAudit.Part4Visible

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Visible
