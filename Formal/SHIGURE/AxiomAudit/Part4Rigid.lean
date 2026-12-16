import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RigidBack
import Formal.SHIGURE.Part4.Ariadne.RigidComparison
import Formal.SHIGURE.Part4.Ariadne.RigidData
import Formal.SHIGURE.Part4.Ariadne.RigidEdge
import Formal.SHIGURE.Part4.Ariadne.RigidEdgeExample
import Formal.SHIGURE.Part4.Ariadne.RigidEquivalence
import Formal.SHIGURE.Part4.Ariadne.RigidExample
import Formal.SHIGURE.Part4.Ariadne.RigidForward
import Formal.SHIGURE.Part4.Ariadne.RigidGroupoid
import Formal.SHIGURE.Part4.Ariadne.RigidObjects

/-! # Kernel audit for strict diagram completions in Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4Rigid

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.RigidIso.vertex,
  SHIGURE.Ariadne.RigidIso.arrow_vertex,
  SHIGURE.Ariadne.RigidIso.ext_app,
  SHIGURE.Ariadne.RigidIso.reident,
  SHIGURE.Ariadne.RigidIso.reident_app,
  SHIGURE.Ariadne.rigidHomEquiv,
  SHIGURE.Ariadne.rigid_forward_inverse,
  SHIGURE.Ariadne.rigid_inverse_forward,
  SHIGURE.Ariadne.rigid_edge,
  SHIGURE.Ariadne.rigid_app,
  SHIGURE.Ariadne.rigid_inverse_edge,
  SHIGURE.Ariadne.rigid_inverse_app,
  SHIGURE.Ariadne.rigid_lift,
  SHIGURE.Ariadne.CoreDiagram,
  SHIGURE.Ariadne.CoreDiagram.diagram,
  SHIGURE.Ariadne.CoreDiagram.diagram_comparison,
  SHIGURE.Ariadne.CoreDiagram.diagram_edge,
  SHIGURE.Ariadne.Rigid,
  SHIGURE.Ariadne.RigidIso,
  SHIGURE.Ariadne.Selection.Admissible,
  SHIGURE.Ariadne.Selection.admissible_of_lift,
  SHIGURE.Ariadne.Selection.admissible_iff,
  SHIGURE.Ariadne.MonoidExample.forget,
  SHIGURE.Ariadne.MonoidExample.selection,
  SHIGURE.Ariadne.MonoidExample.allowed,
  SHIGURE.Ariadne.MonoidExample.excluded,
  SHIGURE.Ariadne.MonoidExample.no_lift,
  SHIGURE.Ariadne.Reident.rigid,
  SHIGURE.Ariadne.Reident.rigid_app,
  SHIGURE.Ariadne.RigidIso.eqToHom_app,
  SHIGURE.Ariadne.rigidFunctor,
  SHIGURE.Ariadne.extractFunctor,
  SHIGURE.Ariadne.rigid_extract_id,
  SHIGURE.Ariadne.extract_rigid_id,
  SHIGURE.Ariadne.rigidEquivalence,
  SHIGURE.Ariadne.ReferenceExample.rigid_comparison,
  SHIGURE.Ariadne.ReferenceExample.no_rigid,
  SHIGURE.Ariadne.ReferenceExample.rigid_detected,
  SHIGURE.Ariadne.Rigid.ofReident,
  SHIGURE.Ariadne.Rigid.ofReident_app,
  SHIGURE.Ariadne.RigidIso.ext,
  SHIGURE.Ariadne.Rigid.groupoid,
  SHIGURE.Ariadne.RigidIso.id_iso,
  SHIGURE.Ariadne.RigidIso.comp_iso,
  SHIGURE.Ariadne.RigidIso.inv_iso,
  SHIGURE.Ariadne.RigidIso.category_inv_iso,
  SHIGURE.Ariadne.Repair.rigid,
  SHIGURE.Ariadne.Rigid.lift,
  SHIGURE.Ariadne.Rigid.lift_spec,
  SHIGURE.Ariadne.Rigid.repair,
  SHIGURE.Ariadne.Rigid.ext,
  SHIGURE.Ariadne.rigidEquiv
]

end SHIGURE.AxiomAudit.Part4Rigid

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Rigid
