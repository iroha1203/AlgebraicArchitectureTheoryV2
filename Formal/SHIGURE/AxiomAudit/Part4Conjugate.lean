import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ConjugateDefect
import Formal.SHIGURE.Part4.Ariadne.ConjugateExample
import Formal.SHIGURE.Part4.Ariadne.ConjugateInverse
import Formal.SHIGURE.Part4.Ariadne.ConjugateKernel
import Formal.SHIGURE.Part4.Ariadne.ConjugateProjection
import Formal.SHIGURE.Part4.Ariadne.ConjugateTransport
import Formal.SHIGURE.Part4.Ariadne.ConjugateVertical
import Formal.SHIGURE.Part4.Ariadne.RelabelArrows
import Formal.SHIGURE.Part4.Ariadne.RelabelData
import Formal.SHIGURE.Part4.Ariadne.RelabelExample
import Formal.SHIGURE.Part4.Ariadne.RelabelInverse
import Formal.SHIGURE.Part4.Ariadne.RelabelLift
import Formal.SHIGURE.Part4.Ariadne.RelabelObjects
import Formal.SHIGURE.Part4.Ariadne.RelabelSupport
import Formal.SHIGURE.Part4.Ariadne.RelabelVertex
import Formal.SHIGURE.Part4.Ariadne.RenameData
import Formal.SHIGURE.Part4.Ariadne.RenameDefect
import Formal.SHIGURE.Part4.Ariadne.RenameEdge
import Formal.SHIGURE.Part4.Ariadne.RenameExample
import Formal.SHIGURE.Part4.Ariadne.RenameFace
import Formal.SHIGURE.Part4.Ariadne.RenamePath

/-! # Kernel audit for primitive comparisons in Theorem 11.9 -/

namespace SHIGURE.AxiomAudit.Part4Conjugate

/-- The Section 11.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Conjugate.defect,
  SHIGURE.Ariadne.Conjugate.test,
  SHIGURE.Ariadne.Conjugate.vertical_symm,
  SHIGURE.Ariadne.Conjugate.vertical_comp,
  SHIGURE.Ariadne.Conjugate.kernel_symm,
  SHIGURE.Ariadne.Conjugate.kernel_comp,
  SHIGURE.Ariadne.Conjugate.kernel,
  SHIGURE.Ariadne.Conjugate.act,
  SHIGURE.Ariadne.Conjugate.zero,
  SHIGURE.Ariadne.Conjugate.project,
  SHIGURE.Ariadne.Conjugate.include_kernel,
  SHIGURE.Ariadne.Conjugate.projectionKernel,
  SHIGURE.Ariadne.Conjugate.projectionKernel_val,
  SHIGURE.Ariadne.Conjugate.transport,
  SHIGURE.Ariadne.Conjugate.edge_transport,
  SHIGURE.Ariadne.Conjugate.mem,
  SHIGURE.Ariadne.Conjugate.vertical,
  SHIGURE.Ariadne.Conjugate.arrow_vertical,
  SHIGURE.Ariadne.Conjugate.square,
  SHIGURE.Ariadne.Relabel.labels,
  SHIGURE.Ariadne.Relabel.arrows,
  SHIGURE.Ariadne.Relabel.app,
  SHIGURE.Ariadne.Relabel.forward,
  SHIGURE.Ariadne.Relabel.Marking,
  SHIGURE.Ariadne.Relabel.names,
  SHIGURE.Ariadne.Relabel.scope,
  SHIGURE.Ariadne.Relabel.mem_scope,
  SHIGURE.Ariadne.Relabel.unchanged,
  SHIGURE.Ariadne.Relabel.noCandidate,
  SHIGURE.Ariadne.Relabel.changed,
  SHIGURE.Ariadne.Relabel.scope_test,
  SHIGURE.Ariadne.Relabel.fullyFaithful,
  SHIGURE.Ariadne.Relabel.backward,
  SHIGURE.Ariadne.Relabel.forward_backward,
  SHIGURE.Ariadne.Relabel.backward_forward,
  SHIGURE.Ariadne.Relabel.candidate,
  SHIGURE.Ariadne.Relabel.lift_of_square,
  SHIGURE.Ariadne.Relabel.reference_lift,
  SHIGURE.Ariadne.Relabel.core,
  SHIGURE.Ariadne.Relabel.lift,
  SHIGURE.Ariadne.Relabel.solutions,
  SHIGURE.Ariadne.Relabel.signed,
  SHIGURE.Ariadne.Relabel.objects,
  SHIGURE.Ariadne.Relabel.operations,
  SHIGURE.Ariadne.Relabel.coordinate,
  SHIGURE.Ariadne.Relabel.op,
  SHIGURE.Ariadne.Relabel.fixed_iff,
  SHIGURE.Ariadne.Relabel.correction_zero,
  SHIGURE.Ariadne.Relabel.support,
  SHIGURE.Ariadne.Relabel.vertices,
  SHIGURE.Ariadne.Relabel.vertices_apply,
  SHIGURE.Ariadne.Relabel.fixed,
  SHIGURE.Ariadne.Relabel.squares,
  SHIGURE.Ariadne.Rename.Names,
  SHIGURE.Ariadne.Rename.Names.graph,
  SHIGURE.Ariadne.Rename.Names.edges,
  SHIGURE.Ariadne.Rename.FaceData,
  SHIGURE.Ariadne.Rename.faceData,
  SHIGURE.Ariadne.Rename.carry,
  SHIGURE.Ariadne.Rename.carry_face,
  SHIGURE.Ariadne.Rename.Compatible,
  SHIGURE.Ariadne.Rename.Comparison,
  SHIGURE.Ariadne.Rename.rho,
  SHIGURE.Ariadne.Rename.delta_square,
  SHIGURE.Ariadne.Rename.delta,
  SHIGURE.Ariadne.Rename.corrections,
  SHIGURE.Ariadne.Rename.corrections_apply,
  SHIGURE.Ariadne.Rename.adjusted,
  SHIGURE.Ariadne.Rename.sameNames,
  SHIGURE.Ariadne.Rename.same_face,
  SHIGURE.Ariadne.Rename.same,
  SHIGURE.Ariadne.Rename.mismatch,
  SHIGURE.Ariadne.Rename.adjusted_path,
  SHIGURE.Ariadne.Rename.sides,
  SHIGURE.Ariadne.Rename.face_iff,
  SHIGURE.Ariadne.Rename.equation,
  SHIGURE.Ariadne.Rename.path,
  SHIGURE.Ariadne.Rename.original_path,
  SHIGURE.Ariadne.Rename.base_path
]

end SHIGURE.AxiomAudit.Part4Conjugate

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Conjugate
