import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RepairArrows
import Formal.SHIGURE.Part4.Ariadne.RepairCoordinate
import Formal.SHIGURE.Part4.Ariadne.RepairData
import Formal.SHIGURE.Part4.Ariadne.RepairEquation
import Formal.SHIGURE.Part4.Ariadne.RepairEquivalence
import Formal.SHIGURE.Part4.Ariadne.RepairExample
import Formal.SHIGURE.Part4.Ariadne.RepairGroupoid
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion
import Formal.SHIGURE.Part4.Ariadne.RepairInverse
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample
import Formal.SHIGURE.Part4.Ariadne.RepairRealize
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery
import Formal.SHIGURE.Part4.Ariadne.RepairSquare
import Formal.SHIGURE.Part4.Ariadne.RepairTranslation

/-! # Kernel audit for actual repairs and their solution groupoids in Theorem 11.5 -/

namespace SHIGURE.AxiomAudit.Part4Repair

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Reident.vertex,
  SHIGURE.Ariadne.Reident.relative,
  SHIGURE.Ariadne.Reident.difference,
  SHIGURE.Ariadne.Reident.admissible,
  SHIGURE.Ariadne.Reident.translate,
  SHIGURE.Ariadne.Reident.ofTranslation,
  SHIGURE.Ariadne.Repair.lift_iff,
  SHIGURE.Ariadne.Repair.ext,
  SHIGURE.Ariadne.Repair.ratio,
  SHIGURE.Ariadne.Repair.coord,
  SHIGURE.Ariadne.Repair.coord_spec,
  SHIGURE.Ariadne.Repair.newLift_coord,
  SHIGURE.Ariadne.Repair.adjusted_coord,
  SHIGURE.Ariadne.Repair.coord_unique,
  SHIGURE.Ariadne.Repair,
  SHIGURE.Ariadne.Reident,
  SHIGURE.Ariadne.Solution,
  SHIGURE.Ariadne.Translation,
  SHIGURE.Ariadne.Solution.relative,
  SHIGURE.Ariadne.reidentEquiv,
  SHIGURE.Ariadne.Reident.vertex_comp,
  SHIGURE.Ariadne.solveFunctor,
  SHIGURE.Ariadne.solve_isEquivalence,
  SHIGURE.Ariadne.ReferenceExample.solution,
  SHIGURE.Ariadne.ReferenceExample.repair,
  SHIGURE.Ariadne.ReferenceExample.no_repair,
  SHIGURE.Ariadne.Reident.ext,
  SHIGURE.Ariadne.Reident.square_iff_conjugation,
  SHIGURE.Ariadne.Reident.conjugation,
  SHIGURE.Ariadne.Repair.groupoid,
  SHIGURE.Ariadne.Reident.id_app,
  SHIGURE.Ariadne.Reident.comp_app,
  SHIGURE.Ariadne.Reident.inv_app,
  SHIGURE.Ariadne.Reident.iso_inv_app,
  SHIGURE.Ariadne.repairInclusion,
  SHIGURE.Ariadne.solutionInclusion,
  SHIGURE.Ariadne.solve_natural,
  SHIGURE.Ariadne.realize_natural,
  SHIGURE.Ariadne.reident_natural,
  SHIGURE.Ariadne.repairInclusion_id,
  SHIGURE.Ariadne.solutionInclusion_id,
  SHIGURE.Ariadne.repairInclusion_comp,
  SHIGURE.Ariadne.solutionInclusion_comp,
  SHIGURE.Ariadne.inverse_natural,
  SHIGURE.Ariadne.Translation.realize,
  SHIGURE.Ariadne.realizeFunctor,
  SHIGURE.Ariadne.Reident.eqToHom_app,
  SHIGURE.Ariadne.Translation.eqToHom_b,
  SHIGURE.Ariadne.solve_realize_id,
  SHIGURE.Ariadne.realize_solve_id,
  SHIGURE.Ariadne.solutionEquivalence,
  SHIGURE.Ariadne.solutionEquivalence_forward_inverse,
  SHIGURE.Ariadne.solutionEquivalence_inverse_forward,
  SHIGURE.Ariadne.solutionEquivalence_forward_app,
  SHIGURE.Ariadne.solutionEquivalence_inverse_app,
  SHIGURE.Ariadne.solutionEquivalence_inverse_lift,
  SHIGURE.Ariadne.ReferenceExample.freeLayout,
  SHIGURE.Ariadne.ReferenceExample.staticRepair,
  SHIGURE.Ariadne.ReferenceExample.loopAction,
  SHIGURE.Ariadne.ReferenceExample.detected_action,
  SHIGURE.Ariadne.Selection.adjusted_eq_base,
  SHIGURE.Ariadne.Solution.realize,
  SHIGURE.Ariadne.Solution.ext,
  SHIGURE.Ariadne.Repair.admissible,
  SHIGURE.Ariadne.Repair.solve,
  SHIGURE.Ariadne.Repair.realize_solve,
  SHIGURE.Ariadne.Solution.solve_realize,
  SHIGURE.Ariadne.repairEquiv,
  SHIGURE.Ariadne.Selection.square_edge_iff,
  SHIGURE.Ariadne.Selection.square_iff,
  SHIGURE.Ariadne.Translation.ext,
  SHIGURE.Ariadne.Solution.groupoid,
  SHIGURE.Ariadne.Translation.id_b,
  SHIGURE.Ariadne.Translation.comp_b,
  SHIGURE.Ariadne.Translation.inv_b,
  SHIGURE.Ariadne.Translation.category_inv_b,
  SHIGURE.Ariadne.Solution.translate,
  SHIGURE.Ariadne.Solution.translate_h,
  SHIGURE.Ariadne.Solution.move,
  SHIGURE.Ariadne.Solution.move_b
]

end SHIGURE.AxiomAudit.Part4Repair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Repair
