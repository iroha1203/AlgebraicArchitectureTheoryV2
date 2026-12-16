import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AdjustmentDefect
import Formal.SHIGURE.Part4.Ariadne.AdjustmentEdge
import Formal.SHIGURE.Part4.Ariadne.AdjustmentExample
import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace
import Formal.SHIGURE.Part4.Ariadne.AdjustmentPath
import Formal.SHIGURE.Part4.Ariadne.AdjustmentScript
import Formal.SHIGURE.Part4.Ariadne.AdjustmentVertex

/-! # Kernel audit for path corrections and differentials in Lemma 11.3 -/

namespace SHIGURE.AxiomAudit.Part4Adjustment

/-- The Section 11.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Frame.adjusted_spec,
  SHIGURE.Ariadne.Frame.adjusted_defect_iff,
  SHIGURE.Ariadne.Frame.adjusted_iff,
  SHIGURE.Ariadne.Selection.newLift,
  SHIGURE.Ariadne.Selection.newLift_over,
  SHIGURE.Ariadne.Selection.adjusted,
  SHIGURE.Ariadne.Selection.adjusted_eq,
  SHIGURE.Ariadne.Selection.adjusted_map,
  SHIGURE.Ariadne.Selection.adjusted_strong,
  SHIGURE.Ariadne.Selection.adjusted_path,
  SHIGURE.Ariadne.ReferenceExample.rightOnly,
  SHIGURE.Ariadne.ReferenceExample.right_equation,
  SHIGURE.Ariadne.ReferenceExample.repaired,
  SHIGURE.Ariadne.ReferenceExample.unchanged,
  SHIGURE.Ariadne.Selection.d1,
  SHIGURE.Ariadne.Selection.d1_face,
  SHIGURE.Ariadne.Frame.d1_d0,
  SHIGURE.Ariadne.Frame.T_context,
  SHIGURE.Ariadne.Selection.C0,
  SHIGURE.Ariadne.Selection.C1,
  SHIGURE.Ariadne.Selection.T,
  SHIGURE.Ariadne.Selection.T_nil,
  SHIGURE.Ariadne.Selection.T_edge,
  SHIGURE.Ariadne.Selection.T_comp,
  SHIGURE.Ariadne.Selection.correction,
  SHIGURE.Ariadne.Frame.weight_d1,
  SHIGURE.Ariadne.Frame.total_d1,
  SHIGURE.Ariadne.Frame.d2_d1,
  SHIGURE.Ariadne.Selection.d0,
  SHIGURE.Ariadne.Selection.d0_edge,
  SHIGURE.Ariadne.Selection.T_d0
]

end SHIGURE.AxiomAudit.Part4Adjustment

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Adjustment
