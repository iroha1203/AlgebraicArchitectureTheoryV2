import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismBasic
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismCone
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismFixed
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismHorizontal
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLayer
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismMove
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismPoint
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismRename
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismSigma
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismThrough
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismWalls

/-! # Kernel audit for the horizontal contraction of relative labels in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Prism

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Prism.Step,
  SHIGURE.Transitivity.Prism.Path,
  SHIGURE.Transitivity.Prism.Retraction,
  SHIGURE.Transitivity.Prism.constant,
  SHIGURE.Transitivity.Prism.drop,
  SHIGURE.Transitivity.Prism.point,
  SHIGURE.Transitivity.Prism.point_zero,
  SHIGURE.Transitivity.Prism.drop_point,
  SHIGURE.Transitivity.Prism.drop_point_succ,
  SHIGURE.Transitivity.Prism.cone,
  SHIGURE.Transitivity.Prism.cone_zero,
  SHIGURE.Transitivity.Prism.coefficient_injective,
  SHIGURE.Transitivity.Prism.label_collision,
  SHIGURE.Transitivity.Prism.path_vertex,
  SHIGURE.Transitivity.Prism.no_path_zero,
  SHIGURE.Transitivity.Prism.no_retraction_zero,
  SHIGURE.Transitivity.Prism.coeffMap_square_ne_poly,
  SHIGURE.Transitivity.Prism.Fixed,
  SHIGURE.Transitivity.Prism.fixedFace,
  SHIGURE.Transitivity.Prism.fixedFace_apply,
  SHIGURE.Transitivity.Prism.pick,
  SHIGURE.Transitivity.Prism.evalRing,
  SHIGURE.Transitivity.Prism.project,
  SHIGURE.Transitivity.Prism.project_apply,
  SHIGURE.Transitivity.Prism.project_pick,
  SHIGURE.Transitivity.Prism.fixedFace_pick,
  SHIGURE.Transitivity.Prism.fixedStep,
  SHIGURE.Transitivity.Prism.labels,
  SHIGURE.Transitivity.Prism.labelFace,
  SHIGURE.Transitivity.Prism.labelAug,
  SHIGURE.Transitivity.Prism.horizontalRetraction,
  SHIGURE.Transitivity.Prism.horizontal_path,
  SHIGURE.Transitivity.Prism.freeze,
  SHIGURE.Transitivity.Prism.restore,
  SHIGURE.Transitivity.Prism.freeze_action,
  SHIGURE.Transitivity.Prism.action_restore,
  SHIGURE.Transitivity.Prism.nextAug,
  SHIGURE.Transitivity.Prism.nextAug_eq,
  SHIGURE.Transitivity.Prism.evalRing_face,
  SHIGURE.Transitivity.Prism.nextLayer,
  SHIGURE.Transitivity.Prism.Layers,
  SHIGURE.Transitivity.Prism.action,
  SHIGURE.Transitivity.Prism.action_apply,
  SHIGURE.Transitivity.Prism.rename,
  SHIGURE.Transitivity.Prism.rename_apply,
  SHIGURE.Transitivity.Prism.move,
  SHIGURE.Transitivity.Prism.move_path,
  SHIGURE.Transitivity.Prism.chosen,
  SHIGURE.Transitivity.Prism.chosen_zero,
  SHIGURE.Transitivity.Prism.chosen_split,
  SHIGURE.Transitivity.Prism.drop_chosen,
  SHIGURE.Transitivity.Prism.cone_finish,
  SHIGURE.Transitivity.Prism.pointed,
  SHIGURE.Transitivity.Prism.poly,
  SHIGURE.Transitivity.Prism.poly_C,
  SHIGURE.Transitivity.Prism.poly_X,
  SHIGURE.Transitivity.Prism.poly_comp,
  SHIGURE.Transitivity.Prism.poly_id,
  SHIGURE.Transitivity.Prism.coeff_poly_id,
  SHIGURE.Transitivity.Prism.coeffMap,
  SHIGURE.Transitivity.Prism.coeff_coeffMap,
  SHIGURE.Transitivity.Prism.face,
  SHIGURE.Transitivity.Prism.deg,
  SHIGURE.Transitivity.Prism.face_eq,
  SHIGURE.Transitivity.Prism.deg_eq,
  SHIGURE.Transitivity.Prism.face_deg_start,
  SHIGURE.Transitivity.Prism.face_deg_finish,
  SHIGURE.Transitivity.Prism.face_deg_inner,
  SHIGURE.Transitivity.Prism.face_deg_low,
  SHIGURE.Transitivity.Prism.face_deg_high,
  SHIGURE.Transitivity.Prism.through,
  SHIGURE.Transitivity.Prism.drop_first,
  SHIGURE.Transitivity.Prism.cone_next,
  SHIGURE.Transitivity.Prism.cone_first,
  SHIGURE.Transitivity.Prism.cone_inner,
  SHIGURE.Transitivity.Prism.cone_low,
  SHIGURE.Transitivity.Prism.cone_high
]

end SHIGURE.AxiomAudit.Part4Prism

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Prism
