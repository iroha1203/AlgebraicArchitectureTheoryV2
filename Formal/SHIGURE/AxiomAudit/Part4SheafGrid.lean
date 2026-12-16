import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridCells
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridCoeff
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridCoeffSquare
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridComparison
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridData
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDecl
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDeclOverlap
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDeclSquare
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridFaces
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridMixedExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridTests

/-! # Kernel audit for two orders of sheaf descent in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4SheafGrid

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafGrid.cellsIso,
  SHIGURE.SheafGrid.coeff_read_atOpen,
  SHIGURE.SheafGrid.coeff_detect,
  SHIGURE.SheafGrid.coeffStage,
  SHIGURE.SheafGrid.coeffChart,
  SHIGURE.SheafGrid.coeffSquare,
  SHIGURE.SheafGrid.CU,
  SHIGURE.SheafGrid.UC,
  SHIGURE.SheafGrid.xi,
  SHIGURE.SheafGrid.xi_formula,
  SHIGURE.SheafGrid.unique,
  SHIGURE.SheafGrid.fixed,
  SHIGURE.SheafGrid.Cells,
  SHIGURE.SheafGrid.CoeffPairs,
  SHIGURE.SheafGrid.DeclPairs,
  SHIGURE.SheafGrid.Corners,
  SHIGURE.SheafGrid.side,
  SHIGURE.SheafGrid.farSide,
  SHIGURE.SheafGrid.corner,
  SHIGURE.SheafGrid.grid,
  SHIGURE.SheafGrid.decl_read,
  SHIGURE.SheafGrid.declStage,
  SHIGURE.SheafGrid.declChart,
  SHIGURE.SheafGrid.declChart_at,
  SHIGURE.SheafGrid.declChart_equiv,
  SHIGURE.SheafGrid.atOverlap,
  SHIGURE.SheafGrid.groupOverlaps,
  SHIGURE.SheafGrid.declPair,
  SHIGURE.SheafGrid.declOverlap,
  SHIGURE.SheafGrid.declOverlap_map,
  SHIGURE.SheafGrid.declOverlap_fullyFaithful,
  SHIGURE.SheafGrid.declSquare,
  SHIGURE.SheafGrid.Example.contrast,
  SHIGURE.SheafGrid.faces,
  SHIGURE.SheafGrid.restrict_equiv,
  SHIGURE.SheafGrid.Example.labels,
  SHIGURE.SheafGrid.Example.coeff,
  SHIGURE.SheafGrid.Example.coeff_ok,
  SHIGURE.SheafGrid.Example.decl,
  SHIGURE.SheafGrid.Example.decl_ok,
  SHIGURE.SheafGrid.Example.consistent_grid,
  SHIGURE.SheafGrid.Example.incompatible,
  SHIGURE.SheafGrid.horizontal,
  SHIGURE.SheafGrid.atOpen,
  SHIGURE.SheafGrid.vertical,
  SHIGURE.SheafGrid.Double,
  SHIGURE.SheafGrid.groupDeclarations
]

end SHIGURE.AxiomAudit.Part4SheafGrid

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafGrid
