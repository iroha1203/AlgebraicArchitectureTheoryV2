import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasCuts
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasData
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasEquation
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasMap
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasQuasi
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasQuasiTest
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasTest
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverAtlas
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverData
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverMeet
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverSupport
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverTest

/-! # Kernel audit for the diagram of local complexes in Section 12.4 -/

namespace SHIGURE.AxiomAudit.Part4CechAtlas

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Cech.Atlas.cuts,
  SHIGURE.Cech.Atlas.cuts_res,
  SHIGURE.Cech.Atlas.closed,
  SHIGURE.Cech.Atlas.commute,
  SHIGURE.Cech.Atlas,
  SHIGURE.Cech.Atlas.row,
  SHIGURE.Cech.Atlas.vertical,
  SHIGURE.Cech.Atlas.grid,
  SHIGURE.Cech.Atlas.equation,
  SHIGURE.Cech.Atlas.augmentation,
  SHIGURE.Cech.Atlas.compare,
  SHIGURE.Cech.Atlas.compare_one,
  SHIGURE.Cech.Atlas.compare_zero,
  SHIGURE.Cech.Atlas.exact_rows,
  SHIGURE.Cech.Atlas.quasi,
  SHIGURE.Cech.Test.duplicate_quasi,
  SHIGURE.Cech.Test.no_global,
  SHIGURE.Cech.Test.duplicate,
  SHIGURE.Cech.Test.productRow,
  SHIGURE.Cech.Test.repeated_closed,
  SHIGURE.Cech.Test.mismatch,
  SHIGURE.Ariadne.CellCover.diagram,
  SHIGURE.Ariadne.CellCover.atlas,
  SHIGURE.Ariadne.CellCover.cuts,
  SHIGURE.Ariadne.CellCover.Name,
  SHIGURE.Ariadne.CellCover.names,
  SHIGURE.Ariadne.CellCover.sets,
  SHIGURE.Ariadne.CellCover.sub,
  SHIGURE.Ariadne.CellCover.inter,
  SHIGURE.Ariadne.CellCover.meet,
  SHIGURE.Ariadne.CellCover.exists_part,
  SHIGURE.Ariadne.CellCover.part,
  SHIGURE.Ariadne.CellCover.names_part,
  SHIGURE.Ariadne.CellCover.inclusion,
  SHIGURE.Ariadne.CellCover.whole_eq,
  SHIGURE.Ariadne.CellCover.vertices,
  SHIGURE.Ariadne.CellCover.edges,
  SHIGURE.Ariadne.CellCover.faces,
  SHIGURE.Ariadne.CellCover.triples,
  SHIGURE.Ariadne.CellCover.Test.both,
  SHIGURE.Ariadne.CellCover.Test.two,
  SHIGURE.Ariadne.CellCover.Test.shared,
  SHIGURE.Ariadne.CellCover.Test.separate
]

end SHIGURE.AxiomAudit.Part4CechAtlas

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CechAtlas
