import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed
import Formal.SHIGURE.Part4.Ariadne.CellDiagramCoverExample
import Formal.SHIGURE.Part4.Ariadne.CellDiagramData
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.CellDiagramIntermediate
import Formal.SHIGURE.Part4.Ariadne.CellDiagramLemmas
import Formal.SHIGURE.Part4.Ariadne.CellDiagramOverlap
import Formal.SHIGURE.Part4.Ariadne.CellDiagramSupport
import Formal.SHIGURE.Part4.Ariadne.CellDiagramUnion
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Kernel audit for typed generators and closed covers in Section 11.1 -/

namespace SHIGURE.AxiomAudit.Part4CellDiagram

/-- The Section 11.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Closed,
  SHIGURE.Ariadne.Closed.Sub,
  SHIGURE.Ariadne.Closed.Sub.refl,
  SHIGURE.Ariadne.Closed.Sub.trans,
  SHIGURE.Ariadne.Closed.Covers,
  SHIGURE.Ariadne.Closed.FiniteCover,
  SHIGURE.Ariadne.CellExample.boundary,
  SHIGURE.Ariadne.CellExample.misses,
  SHIGURE.Ariadne.CellExample.needs_face,
  SHIGURE.Ariadne.CellExample.covers,
  SHIGURE.Ariadne.CellExample.missing_edge,
  SHIGURE.Ariadne.CellExample.missing_face,
  SHIGURE.Ariadne.CellExample.missing_trip,
  SHIGURE.Ariadne.CellExample.strict_sub,
  SHIGURE.Ariadne.CellExample.infinite_generators,
  SHIGURE.Ariadne.CellExample.repeated,
  SHIGURE.Ariadne.Edge,
  SHIGURE.Ariadne.Faces,
  SHIGURE.Ariadne.Step,
  SHIGURE.Ariadne.Faces.steps,
  SHIGURE.Ariadne.Script,
  SHIGURE.Ariadne.Cells,
  SHIGURE.Ariadne.Cells.IsFinite,
  SHIGURE.Ariadne.CellExample.vertex,
  SHIGURE.Ariadne.CellExample.loop,
  SHIGURE.Ariadne.CellExample.faces,
  SHIGURE.Ariadne.CellExample.word,
  SHIGURE.Ariadne.CellExample.roundTrip,
  SHIGURE.Ariadne.CellExample.cells,
  SHIGURE.Ariadne.CellExample.cells_isFinite,
  SHIGURE.Ariadne.CellExample.left_ne_right,
  SHIGURE.Ariadne.CellExample.word_false_ne_word_true,
  SHIGURE.Ariadne.CellExample.script_lengths,
  SHIGURE.Ariadne.Closed.step_paths,
  SHIGURE.Ariadne.Closed.end_path,
  SHIGURE.Ariadne.Closed.during_comp,
  SHIGURE.Ariadne.along_inter,
  SHIGURE.Ariadne.during_inter,
  SHIGURE.Ariadne.Along.mono,
  SHIGURE.Ariadne.During.mono,
  SHIGURE.Ariadne.Closed.inter,
  SHIGURE.Ariadne.Closed.inter_left,
  SHIGURE.Ariadne.Closed.inter_right,
  SHIGURE.Ariadne.Closed.sub_inter,
  SHIGURE.Ariadne.Along,
  SHIGURE.Ariadne.along_comp,
  SHIGURE.Ariadne.Step.inside,
  SHIGURE.Ariadne.During,
  SHIGURE.Ariadne.Closed.union,
  SHIGURE.Ariadne.Closed.sub_union,
  SHIGURE.Ariadne.Closed.union_sub,
  SHIGURE.Ariadne.along_all,
  SHIGURE.Ariadne.during_all,
  SHIGURE.Ariadne.Closed.ext,
  SHIGURE.Ariadne.Closed.whole,
  SHIGURE.Ariadne.Closed.sub_whole,
  SHIGURE.Ariadne.Closed.covers_iff
]

end SHIGURE.AxiomAudit.Part4CellDiagram

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CellDiagram
