import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.TowerComposeCells
import Formal.SHIGURE.Part4.Ariadne.TowerComposeData
import Formal.SHIGURE.Part4.Ariadne.TowerComposeFunctors
import Formal.SHIGURE.Part4.Ariadne.TowerComposeIdentity
import Formal.SHIGURE.Part4.Ariadne.TowerContractAction
import Formal.SHIGURE.Part4.Ariadne.TowerContractCompare
import Formal.SHIGURE.Part4.Ariadne.TowerContractData
import Formal.SHIGURE.Part4.Ariadne.TowerContractFaces
import Formal.SHIGURE.Part4.Ariadne.TowerRenameData
import Formal.SHIGURE.Part4.Ariadne.TowerRenameScope
import Formal.SHIGURE.Part4.Ariadne.TowerRepairAction
import Formal.SHIGURE.Part4.Ariadne.TowerRepairData
import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead

/-! # Kernel audit for repair comparisons of Construction 11.20 -/

namespace SHIGURE.AxiomAudit.Part4TowerRepair

/-- The Section 11.10 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.TowerMap.map0_comp,
  SHIGURE.Ariadne.TowerMap.map1_comp,
  SHIGURE.Ariadne.TowerMap.map2_comp,
  SHIGURE.Ariadne.TowerMap.map3_comp,
  SHIGURE.Ariadne.TowerMap.Preserves.component_comp,
  SHIGURE.Ariadne.TowerMap.comp,
  SHIGURE.Ariadne.TowerMap.send_compose,
  SHIGURE.Ariadne.TowerMap.Preserves.comp,
  SHIGURE.Ariadne.TowerMap.phi_comp,
  SHIGURE.Ariadne.TowerMap.Preserves.solutions_comp,
  SHIGURE.Ariadne.TowerMap.solutions_id,
  SHIGURE.Ariadne.TowerMap.Preserves.repairs_comp,
  SHIGURE.Ariadne.TowerMap.repairs_id,
  SHIGURE.Ariadne.TowerMap.map0_id,
  SHIGURE.Ariadne.TowerMap.map1_id,
  SHIGURE.Ariadne.TowerMap.map2_id,
  SHIGURE.Ariadne.TowerMap.map3_id,
  SHIGURE.Ariadne.TowerMap.component_id,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_repair,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_action,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_reident,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_app,
  SHIGURE.Ariadne.TowerMap.Preserves.after,
  SHIGURE.Ariadne.TowerMap.Preserves.afterRepairs,
  SHIGURE.Ariadne.TowerMap.Preserves.after_op,
  SHIGURE.Ariadne.TowerMap.Preserves.after_one,
  SHIGURE.Ariadne.TowerMap.Preserves.after_zero,
  SHIGURE.Ariadne.Subdivision.Factor.contraction,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_eq,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_natural,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_zero,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_one,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_pair,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_two,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_three,
  SHIGURE.Ariadne.Subdivision.Factor.contraction_defect,
  SHIGURE.Ariadne.TowerMap.Preserves.renamed,
  SHIGURE.Ariadne.TowerMap.Preserves.renamed_op,
  SHIGURE.Ariadne.TowerMap.Preserves.renamed_app,
  SHIGURE.Ariadne.TowerMap.Preserves.renamed_candidate,
  SHIGURE.Ariadne.TowerMap.scope_mono,
  SHIGURE.Ariadne.TowerMap.rename_natural,
  SHIGURE.Ariadne.TowerMap.Preserves.renamed_natural,
  SHIGURE.Ariadne.TowerMap.Preserves.renamed_cancel,
  SHIGURE.Ariadne.TowerMap.Preserves.adjusted,
  SHIGURE.Ariadne.TowerMap.Preserves.newLift,
  SHIGURE.Ariadne.TowerMap.Preserves.op,
  SHIGURE.Ariadne.TowerMap.Preserves.image_lift,
  SHIGURE.Ariadne.TowerMap.Preserves.app,
  SHIGURE.Ariadne.TowerMap.Preserves.app_arrow,
  SHIGURE.Ariadne.TowerMap.Preserves.solution,
  SHIGURE.Ariadne.TowerMap.Preserves.solutions,
  SHIGURE.Ariadne.TowerMap.Preserves.solutions_natural,
  SHIGURE.Ariadne.TowerMap.Preserves.repairs,
  SHIGURE.Ariadne.TowerMap.Preserves.repairs_natural,
  SHIGURE.Ariadne.TowerMap.Preserves.solve,
  SHIGURE.Ariadne.TowerMap.Preserves.solve_edge,
  SHIGURE.Ariadne.TowerMap.Preserves.solve_vertex,
  SHIGURE.Ariadne.TowerMap.Preserves.read_one,
  SHIGURE.Ariadne.TowerMap.Preserves.read_zero
]

end SHIGURE.AxiomAudit.Part4TowerRepair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TowerRepair
