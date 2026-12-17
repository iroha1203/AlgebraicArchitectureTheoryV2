import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PinFrameData
import Formal.SHIGURE.Part4.Ariadne.PinFrameDefect
import Formal.SHIGURE.Part4.Ariadne.PinFrameExample
import Formal.SHIGURE.Part4.Ariadne.PinFrameFixed
import Formal.SHIGURE.Part4.Ariadne.PinFramePath
import Formal.SHIGURE.Part4.Ariadne.PinFrameScript
import Formal.SHIGURE.Part4.Ariadne.PinShapeExample
import Formal.SHIGURE.Part4.Ariadne.PinShapeFaces
import Formal.SHIGURE.Part4.Ariadne.PinShapeFinite
import Formal.SHIGURE.Part4.Ariadne.PinShapeGraph
import Formal.SHIGURE.Part4.Ariadne.PinShapeLayout
import Formal.SHIGURE.Part4.Ariadne.PinShapeNames
import Formal.SHIGURE.Part4.Ariadne.PinShapePart
import Formal.SHIGURE.Part4.Ariadne.PinShapePath
import Formal.SHIGURE.Part4.Ariadne.PinShapePermission
import Formal.SHIGURE.Part4.Ariadne.PinShapeScript
import Formal.SHIGURE.Part4.Ariadne.PinShapeSupport

/-! # Kernel audit for point environments in Proposition 11.10 -/

namespace SHIGURE.AxiomAudit.Part4PinShape

/-- The Section 11.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Pin.duplicate,
  SHIGURE.Ariadne.Pin.source,
  SHIGURE.Ariadne.Pin.reference,
  SHIGURE.Ariadne.Pin.compareAt,
  SHIGURE.Ariadne.Pin.source_old,
  SHIGURE.Ariadne.Pin.source_copy,
  SHIGURE.Ariadne.Pin.reference_old,
  SHIGURE.Ariadne.Pin.reference_copy,
  SHIGURE.Ariadne.Pin.core_copy,
  SHIGURE.Ariadne.Pin.lift_copy,
  SHIGURE.Ariadne.Pin.environment,
  SHIGURE.Ariadne.Pin.new_defect,
  SHIGURE.Ariadne.Pin.new_zero,
  SHIGURE.Ariadne.Pin.second,
  SHIGURE.Ariadne.Pin.denied,
  SHIGURE.Ariadne.Pin.initial_test,
  SHIGURE.Ariadne.Pin.old_defect,
  SHIGURE.Ariadne.Pin.old_zero,
  SHIGURE.Ariadne.Pin.part_fixed_iff,
  SHIGURE.Ariadne.Pin.word_embed,
  SHIGURE.Ariadne.Pin.word_reference,
  SHIGURE.Ariadne.Pin.word_left,
  SHIGURE.Ariadne.Pin.word_right,
  SHIGURE.Ariadne.Pin.aligned,
  SHIGURE.Ariadne.Pin.offset_reindex,
  SHIGURE.Ariadne.Pin.carry_embed,
  SHIGURE.Ariadne.Pin.offset_embed,
  SHIGURE.Ariadne.Pin.replay_embed,
  SHIGURE.Ariadne.Pin.arrow_paste_embed,
  SHIGURE.Ariadne.Pin.coherent_iff,
  SHIGURE.Ariadne.Pin.eligible,
  SHIGURE.Ariadne.Pin.retained,
  SHIGURE.Ariadne.Substitute.faces,
  SHIGURE.Ariadne.Substitute.context,
  SHIGURE.Ariadne.Substitute.reindex,
  SHIGURE.Ariadne.Substitute.step,
  SHIGURE.Ariadne.Substitute.step_positive,
  SHIGURE.Ariadne.Substitute.step_negative,
  SHIGURE.Ariadne.Pin.vertices,
  SHIGURE.Ariadne.Pin.face_names,
  SHIGURE.Ariadne.Pin.triple_names,
  SHIGURE.Ariadne.Pin.shape_finite,
  SHIGURE.Ariadne.Pin.Node,
  SHIGURE.Ariadne.Pin.graph,
  SHIGURE.Ariadne.Pin.Free,
  SHIGURE.Ariadne.Pin.old,
  SHIGURE.Ariadne.Pin.copy,
  SHIGURE.Ariadne.Pin.embed,
  SHIGURE.Ariadne.Pin.extra,
  SHIGURE.Ariadne.Pin.shape,
  SHIGURE.Ariadne.Pin.layout,
  SHIGURE.Ariadne.Pin.shared,
  SHIGURE.Ariadne.Pin.fresh,
  SHIGURE.Ariadne.Pin.scope,
  SHIGURE.Ariadne.Pin.scope_shared,
  SHIGURE.Ariadne.Pin.forbidden,
  SHIGURE.Ariadne.Pin.cases_candidate,
  SHIGURE.Ariadne.Pin.names,
  SHIGURE.Ariadne.Pin.names_old,
  SHIGURE.Ariadne.Pin.names_copy,
  SHIGURE.Ariadne.Pin.old_injective,
  SHIGURE.Ariadne.Pin.old_ne_copy,
  SHIGURE.Ariadne.Pin.part,
  SHIGURE.Ariadne.Pin.vertex_part,
  SHIGURE.Ariadne.Pin.edge_part,
  SHIGURE.Ariadne.Pin.copy_outside,
  SHIGURE.Ariadne.Pin.along_embed_iff,
  SHIGURE.Ariadne.Pin.during_embed_iff,
  SHIGURE.Ariadne.Substitute,
  SHIGURE.Ariadne.Substitute.path,
  SHIGURE.Ariadne.Substitute.path_nil,
  SHIGURE.Ariadne.Substitute.path_cons,
  SHIGURE.Ariadne.Substitute.path_comp,
  SHIGURE.Ariadne.Pin.candidate_iff,
  SHIGURE.Ariadne.Pin.always_iff,
  SHIGURE.Ariadne.Pin.scope_mono,
  SHIGURE.Ariadne.Substitute.script,
  SHIGURE.Ariadne.Substitute.cells,
  SHIGURE.Ariadne.Substitute.script_length,
  SHIGURE.Ariadne.Substitute.along,
  SHIGURE.Ariadne.Substitute.inside_reindex,
  SHIGURE.Ariadne.Substitute.inside,
  SHIGURE.Ariadne.Substitute.during
]

end SHIGURE.AxiomAudit.Part4PinShape

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PinShape
