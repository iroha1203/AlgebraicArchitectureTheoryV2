import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ReferenceAgreement
import Formal.SHIGURE.Part4.Ariadne.ReferenceData
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefectExample
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample
import Formal.SHIGURE.Part4.Ariadne.ReferenceFaces
import Formal.SHIGURE.Part4.Ariadne.ReferenceKernel
import Formal.SHIGURE.Part4.Ariadne.ReferencePath
import Formal.SHIGURE.Part4.Ariadne.ReferenceRejected
import Formal.SHIGURE.Part4.Ariadne.ReferenceTransport

/-! # Kernel audit for reference operations and the defect in Section 11.1 -/

namespace SHIGURE.AxiomAudit.Part4Reference

/-- The Section 11.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Selection.act_comm,
  SHIGURE.Ariadne.Frame.rho_face,
  SHIGURE.Ariadne.Frame.rho_context,
  SHIGURE.Ariadne.Frame.rho_step,
  SHIGURE.Ariadne.Frame.rho_script,
  SHIGURE.Ariadne.Selection,
  SHIGURE.Ariadne.Selection.base,
  SHIGURE.Ariadne.Selection.base_map,
  SHIGURE.Ariadne.Selection.base_strong,
  SHIGURE.Ariadne.Selection.base_projected,
  SHIGURE.Ariadne.Selection.path,
  SHIGURE.Ariadne.Selection.path_edge,
  SHIGURE.Ariadne.Selection.strong_path,
  SHIGURE.Ariadne.Selection.projected_path,
  SHIGURE.Ariadne.Selection.first,
  SHIGURE.Ariadne.Frame.exists_defect,
  SHIGURE.Ariadne.Frame.delta,
  SHIGURE.Ariadne.Frame.delta_spec,
  SHIGURE.Ariadne.Frame.delta_unique,
  SHIGURE.Ariadne.Frame.delta_zero_iff,
  SHIGURE.Ariadne.ReferenceExample.delta_coordinate,
  SHIGURE.Ariadne.ReferenceExample.delta_iff,
  SHIGURE.Ariadne.ReferenceExample.contrast,
  SHIGURE.Ariadne.ReferenceExample.p,
  SHIGURE.Ariadne.ReferenceExample.selection,
  SHIGURE.Ariadne.ReferenceExample.base_eq_id,
  SHIGURE.Ariadne.ReferenceExample.path_eq_id,
  SHIGURE.Ariadne.ReferenceExample.rho_eq_self,
  SHIGURE.Ariadne.ReferenceExample.edge_bijective,
  SHIGURE.Ariadne.ReferenceExample.coordinate,
  SHIGURE.Ariadne.ReferenceExample.act_coordinate,
  SHIGURE.Ariadne.ReferenceExample.frame,
  SHIGURE.Ariadne.ReferenceExample.compare_arrow,
  SHIGURE.Ariadne.Frame,
  SHIGURE.Ariadne.Frame.rho_bijective,
  SHIGURE.Ariadne.Frame.rhoEquiv,
  SHIGURE.Ariadne.Frame.rhoEquiv_apply,
  SHIGURE.Ariadne.Selection.A,
  SHIGURE.Ariadne.Selection.additive,
  SHIGURE.Ariadne.Selection.coordinates,
  SHIGURE.Ariadne.Selection.vertical,
  SHIGURE.Ariadne.Selection.iota,
  SHIGURE.Ariadne.Selection.act,
  SHIGURE.Ariadne.Selection.act_map,
  SHIGURE.Ariadne.Selection.act_zero,
  SHIGURE.Ariadne.Selection.act_add,
  SHIGURE.Ariadne.Selection.act_injective,
  SHIGURE.Ariadne.Selection.cancel_act,
  SHIGURE.Ariadne.Operations,
  SHIGURE.Ariadne.Operations.assignments,
  SHIGURE.Ariadne.Operations.path,
  SHIGURE.Ariadne.Operations.path_nil,
  SHIGURE.Ariadne.Operations.path_cons,
  SHIGURE.Ariadne.Operations.path_edge,
  SHIGURE.Ariadne.Operations.path_comp,
  SHIGURE.Ariadne.Operations.path_strong,
  SHIGURE.Ariadne.Operations.projected_strong,
  SHIGURE.Ariadne.ReferenceExample.named,
  SHIGURE.Ariadne.ReferenceExample.visible,
  SHIGURE.Ariadne.ReferenceExample.visible_path,
  SHIGURE.Ariadne.ReferenceExample.rejected,
  SHIGURE.Ariadne.ReferenceExample.incompatible_lift,
  SHIGURE.Ariadne.Selection.rho,
  SHIGURE.Ariadne.Selection.rho_spec,
  SHIGURE.Ariadne.Selection.rho_unique,
  SHIGURE.Ariadne.Selection.rho_nil,
  SHIGURE.Ariadne.Selection.path_comp,
  SHIGURE.Ariadne.Selection.rho_comp,
  SHIGURE.Ariadne.Selection.edgeRho,
  SHIGURE.Ariadne.Selection.edge_spec
]

end SHIGURE.AxiomAudit.Part4Reference

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Reference
