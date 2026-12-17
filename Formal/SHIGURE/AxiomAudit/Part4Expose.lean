import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ExportedData
import Formal.SHIGURE.Part4.Ariadne.ExportedEdges
import Formal.SHIGURE.Part4.Ariadne.ExportedExample
import Formal.SHIGURE.Part4.Ariadne.ExportedExternal
import Formal.SHIGURE.Part4.Ariadne.ExportedRead
import Formal.SHIGURE.Part4.Ariadne.ExportedVertices
import Formal.SHIGURE.Part4.Ariadne.ExposeCandidate
import Formal.SHIGURE.Part4.Ariadne.ExposeCompose
import Formal.SHIGURE.Part4.Ariadne.ExposeData
import Formal.SHIGURE.Part4.Ariadne.ExposeExample
import Formal.SHIGURE.Part4.Ariadne.ExposeExternal
import Formal.SHIGURE.Part4.Ariadne.ExposeForward
import Formal.SHIGURE.Part4.Ariadne.ExposeRead
import Formal.SHIGURE.Part4.Ariadne.ExposeStrict

/-! # Kernel audit for shared projections and generated families in Theorem 11.9 -/

namespace SHIGURE.AxiomAudit.Part4Expose

/-- The Section 11.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Exported.transfer,
  SHIGURE.Ariadne.Exported.restore,
  SHIGURE.Ariadne.Exported.decode,
  SHIGURE.Ariadne.Exported.actual,
  SHIGURE.Ariadne.Exported.transfer_restore,
  SHIGURE.Ariadne.Exported.decode_restore,
  SHIGURE.Ariadne.Exported.restore_transfer,
  SHIGURE.Ariadne.Exported.recover_shared,
  SHIGURE.Ariadne.Exported.transfer_point,
  SHIGURE.Ariadne.Exported.transfer_operation,
  SHIGURE.Ariadne.Exported.transfer_shared,
  SHIGURE.Ariadne.Exported.transfer_candidate,
  SHIGURE.Ariadne.Exported.marking,
  SHIGURE.Ariadne.Exported.detect,
  SHIGURE.Ariadne.Exported.replace,
  SHIGURE.Ariadne.Exported.shared,
  SHIGURE.Ariadne.Exported.value,
  SHIGURE.Ariadne.Exported.imageValue,
  SHIGURE.Ariadne.Exported.candidate,
  SHIGURE.Ariadne.Exported.forward_vertex,
  SHIGURE.Ariadne.Exported.transfer_vertex,
  SHIGURE.Ariadne.Expose.value,
  SHIGURE.Ariadne.Expose.imageValue,
  SHIGURE.Ariadne.Expose.forward_value,
  SHIGURE.Ariadne.Expose.backward_value,
  SHIGURE.Ariadne.Expose.allowed_image,
  SHIGURE.Ariadne.Expose.comp_inverse,
  SHIGURE.Ariadne.Expose.comp_projection,
  SHIGURE.Ariadne.Expose.comp_candidate,
  SHIGURE.Ariadne.Expose.Reading,
  SHIGURE.Ariadne.Expose.readingGroupoid,
  SHIGURE.Ariadne.Expose.label,
  SHIGURE.Ariadne.Expose.transport,
  SHIGURE.Ariadne.Expose.square,
  SHIGURE.Ariadne.Expose.loop,
  SHIGURE.Ariadne.Expose.backward_shared,
  SHIGURE.Ariadne.Expose.replace,
  SHIGURE.Ariadne.Expose.reading_ext,
  SHIGURE.Ariadne.Expose.shared_edge,
  SHIGURE.Ariadne.Expose.shared_vertex,
  SHIGURE.Ariadne.Expose.shared,
  SHIGURE.Ariadne.Expose.read,
  SHIGURE.Ariadne.Expose.renamed,
  SHIGURE.Ariadne.Expose.inverse_shared,
  SHIGURE.Ariadne.Expose.inverse_values,
  SHIGURE.Ariadne.Expose.external
]

end SHIGURE.AxiomAudit.Part4Expose

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Expose
