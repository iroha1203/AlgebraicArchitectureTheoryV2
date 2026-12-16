import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.LocalRepairComposition
import Formal.SHIGURE.Part4.Ariadne.LocalRepairData
import Formal.SHIGURE.Part4.Ariadne.LocalRepairExample
import Formal.SHIGURE.Part4.Ariadne.LocalRepairPlan
import Formal.SHIGURE.Part4.Ariadne.LocalRepairRatio
import Formal.SHIGURE.Part4.Ariadne.LocalRepairRecovery
import Formal.SHIGURE.Part4.Ariadne.LocalRepairRestrict

/-! # Kernel audit for actual local repair objects in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4LocalRepair

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.LocalRepair.ext_inside,
  SHIGURE.Ariadne.LocalRepair.restrict_refl,
  SHIGURE.Ariadne.LocalRepair.restrict_trans,
  SHIGURE.Ariadne.LocalRepair.restrict_ofGlobal,
  SHIGURE.Ariadne.LocalRepair,
  SHIGURE.Ariadne.LocalSolution,
  SHIGURE.Ariadne.LocalSolution.relative,
  SHIGURE.Ariadne.LocalSolution.realize,
  SHIGURE.Ariadne.ReferenceExample.facePlan,
  SHIGURE.Ariadne.ReferenceExample.facePlan_op,
  SHIGURE.Ariadne.ReferenceExample.facePlan_required,
  SHIGURE.Ariadne.LocalSolution.ext,
  SHIGURE.Ariadne.LocalSolution.restrict,
  SHIGURE.Ariadne.LocalSolution.ofGlobal,
  SHIGURE.Ariadne.LocalSolution.restrict_refl,
  SHIGURE.Ariadne.LocalSolution.restrict_trans,
  SHIGURE.Ariadne.LocalSolution.restrict_ofGlobal,
  SHIGURE.Ariadne.LocalRepair.ext,
  SHIGURE.Ariadne.LocalRepair.lift_out,
  SHIGURE.Ariadne.LocalRepair.ratio,
  SHIGURE.Ariadne.LocalRepair.coord,
  SHIGURE.Ariadne.LocalRepair.coord_spec,
  SHIGURE.Ariadne.LocalRepair.newLift_coord,
  SHIGURE.Ariadne.LocalRepair.adjusted_coord,
  SHIGURE.Ariadne.LocalRepair.coord_fixed,
  SHIGURE.Ariadne.LocalRepair.coord_out,
  SHIGURE.Ariadne.LocalRepair.extend_coord,
  SHIGURE.Ariadne.LocalRepair.adjusted_cut_coord,
  SHIGURE.Ariadne.LocalRepair.solve,
  SHIGURE.Ariadne.LocalRepair.realize_solve,
  SHIGURE.Ariadne.LocalSolution.solve_realize,
  SHIGURE.Ariadne.localRepairEquiv,
  SHIGURE.Ariadne.LocalRepair.restrict,
  SHIGURE.Ariadne.LocalRepair.solve_restrict,
  SHIGURE.Ariadne.LocalRepair.restrict_op,
  SHIGURE.Ariadne.LocalRepair.restrict_lift,
  SHIGURE.Ariadne.LocalRepair.ofGlobal,
  SHIGURE.Ariadne.LocalRepair.solve_ofGlobal,
  SHIGURE.Ariadne.LocalRepair.ofGlobal_op,
  SHIGURE.Ariadne.LocalRepair.ofGlobal_lift
]

end SHIGURE.AxiomAudit.Part4LocalRepair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LocalRepair
