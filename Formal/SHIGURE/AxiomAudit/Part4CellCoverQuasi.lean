import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverEquation
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverMarked
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverMarkedTest
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverQuasi
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverQuasiTest
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRow
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRowEdge
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRowFace
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRowTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverSolvable
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverTail
import Formal.SHIGURE.Part4.DeformationsObstructions.FreeCellsGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.FreeCellsLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.FreeCellsTest

/-! # Kernel audit for projection kernels and total cohomology in Section 12.4 -/

namespace SHIGURE.AxiomAudit.Part4CellCoverQuasi

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.CellCover.patch,
  SHIGURE.Ariadne.CellCover.inside,
  SHIGURE.Ariadne.CellCover.equation,
  SHIGURE.Ariadne.CellCover.iso,
  SHIGURE.Ariadne.CellCover.marked_zero,
  SHIGURE.Ariadne.CellCover.equivalence,
  SHIGURE.Ariadne.CellCover.residual,
  SHIGURE.Ariadne.CellCover.face,
  SHIGURE.Ariadne.CellCover.marked,
  SHIGURE.Ariadne.CellCover.marked_eq,
  SHIGURE.Ariadne.CellCover.Test.vanishes,
  SHIGURE.Ariadne.CellCover.Test.compatible,
  SHIGURE.Ariadne.CellCover.Test.incompatible,
  SHIGURE.Ariadne.CellCover.rows,
  SHIGURE.Ariadne.CellCover.quasi,
  SHIGURE.Ariadne.CellCover.Test.covered,
  SHIGURE.Ariadne.CellCover.Test.missing,
  SHIGURE.Ariadne.CellCover.Test.comparison,
  SHIGURE.Ariadne.CellCover.RowData,
  SHIGURE.Ariadne.CellCover.vertexRow,
  SHIGURE.Ariadne.CellCover.edgeRow,
  SHIGURE.Ariadne.CellCover.faceRow,
  SHIGURE.Ariadne.CellCover.tripleRow,
  SHIGURE.Ariadne.CellCover.solvable,
  SHIGURE.Ariadne.CellCover.total_iff,
  SHIGURE.Ariadne.CellCover.tailRow,
  SHIGURE.Ariadne.FreeCells.Index,
  SHIGURE.Ariadne.FreeCells.fill,
  SHIGURE.Ariadne.FreeCells.ambient,
  SHIGURE.Ariadne.FreeCells.ambient_apply,
  SHIGURE.Ariadne.FreeCells.onPiece,
  SHIGURE.Ariadne.FreeCells.project_apply,
  SHIGURE.Ariadne.FreeCells.Test.unit,
  SHIGURE.Ariadne.FreeCells.Test.fixed,
  SHIGURE.Ariadne.FreeCells.Test.retained
]

end SHIGURE.AxiomAudit.Part4CellCoverQuasi

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CellCoverQuasi
