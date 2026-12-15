import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelAction
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelAxis
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelColumn
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelExact
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelFace
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelOver
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelPositive
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelStage
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelVertex

/-! # Kernel audit for the original vertical augmentation in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Relabel

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Relabel.extend_right,
  SHIGURE.Transitivity.Relabel.lift_eq,
  SHIGURE.Transitivity.Relabel.basePoint,
  SHIGURE.Transitivity.Relabel.toPoint,
  SHIGURE.Transitivity.Relabel.toPoint_natural,
  SHIGURE.Transitivity.Relabel.pointIso,
  SHIGURE.Transitivity.Relabel.vertical,
  SHIGURE.Transitivity.Relabel.column,
  SHIGURE.Transitivity.Relabel.arrow,
  SHIGURE.Transitivity.Relabel.arrow_surjective,
  SHIGURE.Transitivity.Relabel.first_exact,
  SHIGURE.Transitivity.Relabel.initial_exact,
  SHIGURE.Transitivity.Relabel.face,
  SHIGURE.Transitivity.Relabel.face_right,
  SHIGURE.Transitivity.Relabel.extra,
  SHIGURE.Transitivity.Relabel.extra_face_zero,
  SHIGURE.Transitivity.Relabel.extra_face_one,
  SHIGURE.Transitivity.Relabel.extra_face_succ,
  SHIGURE.Transitivity.Relabel.extend_over,
  SHIGURE.Transitivity.Relabel.bySet,
  SHIGURE.Transitivity.Relabel.bySet_congr,
  SHIGURE.Transitivity.Relabel.bySet_comp,
  SHIGURE.Transitivity.Relabel.bySet_id,
  SHIGURE.Transitivity.Relabel.raised,
  SHIGURE.Transitivity.Relabel.raised_face,
  SHIGURE.Transitivity.Relabel.first,
  SHIGURE.Transitivity.Relabel.second,
  SHIGURE.Transitivity.Relabel.later,
  SHIGURE.Transitivity.Relabel.parallel_lift,
  SHIGURE.Transitivity.Relabel.raised_zero,
  SHIGURE.Transitivity.Relabel.raised_succ,
  SHIGURE.Transitivity.Relabel.column_zero,
  SHIGURE.Transitivity.Relabel.column_succ,
  SHIGURE.Transitivity.Relabel.extend,
  SHIGURE.Transitivity.Relabel.extend_zero,
  SHIGURE.Transitivity.Relabel.extend_succ,
  SHIGURE.Transitivity.Relabel.name_ext,
  SHIGURE.Transitivity.Relabel.extend_comp,
  SHIGURE.Transitivity.Relabel.extend_id,
  SHIGURE.Transitivity.Relabel.split_label,
  SHIGURE.Transitivity.Relabel.split,
  SHIGURE.Transitivity.Relabel.split_lift,
  SHIGURE.Transitivity.Relabel.split_example
]

end SHIGURE.AxiomAudit.Part4Relabel

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Relabel
