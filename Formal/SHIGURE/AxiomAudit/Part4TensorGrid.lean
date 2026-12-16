import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionData
import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionExample
import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionGlobal
import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCells
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCoeff
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCoeffChart
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCoeffSquare
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridData
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDecl
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDeclOverlap
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridDeclSquare
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridFaces
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridTests
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridTwistExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridZariski

/-! # Kernel audit for double descent of partial tensor models in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4TensorGrid

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DomainCover.Nerve.onCharts,
  SHIGURE.DomainCover.Nerve.onPairs,
  SHIGURE.DomainCover.Nerve.reduct,
  SHIGURE.DomainCover.Nerve.coherent_iff_pieces,
  SHIGURE.DomainCover.Nerve.Example.comparison_contrast,
  SHIGURE.DomainCover.Nerve.Example.collapse_square_cell,
  SHIGURE.DomainCover.Nerve.compareReductIso,
  SHIGURE.DomainCover.Nerve.compareReductIso_hom,
  SHIGURE.DomainCover.Nerve.jointChange,
  SHIGURE.DomainCover.Nerve.jointExchange,
  SHIGURE.DomainCover.Nerve.jointExchange_hom,
  SHIGURE.TensorGrid.cellsIso,
  SHIGURE.TensorGrid.coeff_read_atChart,
  SHIGURE.TensorGrid.coeff_detect,
  SHIGURE.TensorGrid.coeffStage,
  SHIGURE.TensorGrid.piece_equiv,
  SHIGURE.TensorGrid.coeffChart,
  SHIGURE.TensorGrid.coeffChart_equiv,
  SHIGURE.TensorGrid.coeffOverlap,
  SHIGURE.TensorGrid.coeffOverlap_fullyFaithful,
  SHIGURE.TensorGrid.coeffSquare,
  SHIGURE.TensorGrid.CU,
  SHIGURE.TensorGrid.UC,
  SHIGURE.TensorGrid.xi,
  SHIGURE.TensorGrid.xi_formula,
  SHIGURE.TensorGrid.unique,
  SHIGURE.TensorGrid.fixed,
  SHIGURE.TensorGrid.Charts,
  SHIGURE.TensorGrid.Overlaps,
  SHIGURE.TensorGrid.source,
  SHIGURE.TensorGrid.target,
  SHIGURE.TensorGrid.Cells,
  SHIGURE.TensorGrid.CoeffOverlaps,
  SHIGURE.TensorGrid.DeclPairs,
  SHIGURE.TensorGrid.Corners,
  SHIGURE.TensorGrid.side,
  SHIGURE.TensorGrid.farSide,
  SHIGURE.TensorGrid.corner,
  SHIGURE.TensorGrid.grid,
  SHIGURE.TensorGrid.decl_read,
  SHIGURE.TensorGrid.declStage,
  SHIGURE.TensorGrid.declChart,
  SHIGURE.TensorGrid.declChart_at,
  SHIGURE.TensorGrid.declChart_equiv,
  SHIGURE.TensorGrid.atOverlap,
  SHIGURE.TensorGrid.groupOverlaps,
  SHIGURE.TensorGrid.declPair,
  SHIGURE.TensorGrid.declOverlap,
  SHIGURE.TensorGrid.declOverlap_map,
  SHIGURE.TensorGrid.declOverlap_fullyFaithful,
  SHIGURE.TensorGrid.declSquare,
  SHIGURE.TensorGrid.Example.grid_contrast,
  SHIGURE.TensorGrid.faces,
  SHIGURE.TensorGrid.restrict_equiv,
  SHIGURE.TensorGrid.horizontal,
  SHIGURE.TensorGrid.atChart,
  SHIGURE.TensorGrid.vertical,
  SHIGURE.TensorGrid.Double,
  SHIGURE.TensorGrid.groupDeclarations,
  SHIGURE.TensorGrid.Example.sign_example,
  SHIGURE.TensorGrid.Example.horizontal_contrast,
  SHIGURE.TensorGrid.Example.vertical_contrast,
  SHIGURE.TensorGrid.zariski_chart,
  SHIGURE.TensorGrid.zariski_unique
]

end SHIGURE.AxiomAudit.Part4TensorGrid

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorGrid
