import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RestrictApplication
import Formal.SHIGURE.Part4.Ariadne.RestrictBack
import Formal.SHIGURE.Part4.Ariadne.RestrictCompletion
import Formal.SHIGURE.Part4.Ariadne.RestrictCompletionExample
import Formal.SHIGURE.Part4.Ariadne.RestrictData
import Formal.SHIGURE.Part4.Ariadne.RestrictDiagram
import Formal.SHIGURE.Part4.Ariadne.RestrictExample
import Formal.SHIGURE.Part4.Ariadne.RestrictStrict

/-! # Kernel audit for the fixed shape and Chapter 8 completion in Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4Restrict

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.completeRepair,
  SHIGURE.Ariadne.completeRepair_app,
  SHIGURE.Ariadne.repairOfComparison,
  SHIGURE.Ariadne.completeRepairHomEquiv,
  SHIGURE.Ariadne.completeRepair_faithful,
  SHIGURE.Ariadne.Rigid.completion_fixed,
  SHIGURE.Ariadne.Rigid.ofCompletionHom,
  SHIGURE.Ariadne.Rigid.completionHomEquiv,
  SHIGURE.Ariadne.Rigid.completion,
  SHIGURE.Ariadne.Rigid.fixed_square,
  SHIGURE.Ariadne.Rigid.completionMap,
  SHIGURE.Ariadne.Rigid.completionFunctor,
  SHIGURE.Ariadne.Rigid.completionFunctor_iso,
  SHIGURE.Ariadne.ReferenceExample.free_fixed,
  SHIGURE.Ariadne.ReferenceExample.completion_detected,
  SHIGURE.Ariadne.Closed.Point,
  SHIGURE.Ariadne.Closed.pointQuiver,
  SHIGURE.Ariadne.Closed.insidePath,
  SHIGURE.Ariadne.Closed.skeleton,
  SHIGURE.Ariadne.Closed.forgetEdge,
  SHIGURE.Ariadne.Closed.localOps,
  SHIGURE.Ariadne.Closed.localOps_path,
  SHIGURE.Ariadne.Closed.localDiagram,
  SHIGURE.Ariadne.Closed.inclusionDiagram,
  SHIGURE.Ariadne.Closed.index,
  SHIGURE.Ariadne.Closed.index_vertex,
  SHIGURE.Ariadne.Closed.index_edge,
  SHIGURE.Ariadne.Closed.index_comparison,
  SHIGURE.Ariadne.Closed.fixedData,
  SHIGURE.Ariadne.Closed.fixedDiagram,
  SHIGURE.Ariadne.Closed.fixedDiagram_edge,
  SHIGURE.Ariadne.Closed.fixedDiagram_comparison,
  SHIGURE.Ariadne.ReferenceExample.retained,
  SHIGURE.Ariadne.ReferenceExample.retained_edge,
  SHIGURE.Ariadne.ReferenceExample.omitted_edge,
  SHIGURE.Ariadne.ReferenceExample.fixed_loop_map,
  SHIGURE.Ariadne.Rigid.restrict_edge,
  SHIGURE.Ariadne.Rigid.restrict_comparison,
  SHIGURE.Ariadne.Rigid.restrict_eq,
  SHIGURE.Ariadne.Rigid.identification,
  SHIGURE.Ariadne.Rigid.identification_app
]

end SHIGURE.AxiomAudit.Part4Restrict

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Restrict
