import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ReplanAssemble
import Formal.SHIGURE.Part4.Ariadne.ReplanCoordinate
import Formal.SHIGURE.Part4.Ariadne.ReplanCover
import Formal.SHIGURE.Part4.Ariadne.ReplanData
import Formal.SHIGURE.Part4.Ariadne.ReplanDivide
import Formal.SHIGURE.Part4.Ariadne.ReplanExample
import Formal.SHIGURE.Part4.Ariadne.ReplanExtend
import Formal.SHIGURE.Part4.Ariadne.ReplanInput
import Formal.SHIGURE.Part4.Ariadne.ReplanSelect
import Formal.SHIGURE.Part4.Ariadne.ReplanSeparate

/-! # Kernel audit for finite re-encoding in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Replan

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Replan.assemble,
  SHIGURE.Ariadne.Replan.decode_eq,
  SHIGURE.Ariadne.Replan.coordinate,
  SHIGURE.Ariadne.Replan.cover_edge,
  SHIGURE.Ariadne.Replan.cover_vertex,
  SHIGURE.Ariadne.Replan.outside,
  SHIGURE.Ariadne.Replan.outside_iff,
  SHIGURE.Ariadne.Replan.membership,
  SHIGURE.Ariadne.Replan.divide,
  SHIGURE.Ariadne.Replan.divide_eq,
  SHIGURE.Ariadne.ReferenceExample.outside_test,
  SHIGURE.Ariadne.ReferenceExample.divide_labels,
  SHIGURE.Ariadne.Replan.extend,
  SHIGURE.Ariadne.Replan.extend_apply,
  SHIGURE.Ariadne.Replan.computed,
  SHIGURE.Ariadne.Replan.input,
  SHIGURE.Ariadne.Replan.ready,
  SHIGURE.Ariadne.Replan.from_read,
  SHIGURE.Ariadne.Replan.mask_apply,
  SHIGURE.Ariadne.Replan.select,
  SHIGURE.Ariadne.Replan.select_eq,
  SHIGURE.Ariadne.Replan.separate_edge,
  SHIGURE.Ariadne.Replan.separate_vertex
]

end SHIGURE.AxiomAudit.Part4Replan

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Replan
