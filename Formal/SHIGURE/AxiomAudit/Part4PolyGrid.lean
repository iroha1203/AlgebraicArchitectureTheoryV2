import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCells
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeff
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeffChart
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeffSquare
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridComparison
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridData
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDecl
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDeclOverlap
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDeclSquare
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridFaces
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridTests
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridTwistExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridZariski

/-! # Kernel audit for the polynomial grid and marked exchange in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4PolyGrid

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolyGrid.cellsIso,
  SHIGURE.PolyGrid.coeff_read_atChart,
  SHIGURE.PolyGrid.coeff_detect,
  SHIGURE.PolyGrid.coeffStage,
  SHIGURE.PolyGrid.piece_equiv,
  SHIGURE.PolyGrid.coeffChart,
  SHIGURE.PolyGrid.coeffChart_equiv,
  SHIGURE.PolyGrid.coeffOverlap,
  SHIGURE.PolyGrid.coeffOverlap_fullyFaithful,
  SHIGURE.PolyGrid.coeffSquare,
  SHIGURE.PolyGrid.CU,
  SHIGURE.PolyGrid.UC,
  SHIGURE.PolyGrid.xi,
  SHIGURE.PolyGrid.xi_formula,
  SHIGURE.PolyGrid.unique,
  SHIGURE.PolyGrid.fixed,
  SHIGURE.PolyGrid.Charts,
  SHIGURE.PolyGrid.Overlaps,
  SHIGURE.PolyGrid.source,
  SHIGURE.PolyGrid.target,
  SHIGURE.PolyGrid.Cells,
  SHIGURE.PolyGrid.CoeffOverlaps,
  SHIGURE.PolyGrid.DeclPairs,
  SHIGURE.PolyGrid.Corners,
  SHIGURE.PolyGrid.side,
  SHIGURE.PolyGrid.farSide,
  SHIGURE.PolyGrid.corner,
  SHIGURE.PolyGrid.grid,
  SHIGURE.PolyGrid.decl_read,
  SHIGURE.PolyGrid.declStage,
  SHIGURE.PolyGrid.declChart,
  SHIGURE.PolyGrid.declChart_at,
  SHIGURE.PolyGrid.declChart_equiv,
  SHIGURE.PolyGrid.atOverlap,
  SHIGURE.PolyGrid.groupOverlaps,
  SHIGURE.PolyGrid.declPair,
  SHIGURE.PolyGrid.declOverlap,
  SHIGURE.PolyGrid.declOverlap_map,
  SHIGURE.PolyGrid.declOverlap_fullyFaithful,
  SHIGURE.PolyGrid.declSquare,
  SHIGURE.PolyGrid.Example.grid_contrast,
  SHIGURE.PolyGrid.faces,
  SHIGURE.PolyGrid.restrict_equiv,
  SHIGURE.PolyGrid.horizontal,
  SHIGURE.PolyGrid.atChart,
  SHIGURE.PolyGrid.vertical,
  SHIGURE.PolyGrid.Double,
  SHIGURE.PolyGrid.groupDeclarations,
  SHIGURE.PolyGrid.Example.horizontal_contrast,
  SHIGURE.PolyGrid.Example.vertical_contrast,
  SHIGURE.PolyGrid.zariski_chart,
  SHIGURE.PolyGrid.zariski_unique
]

end SHIGURE.AxiomAudit.Part4PolyGrid

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolyGrid
