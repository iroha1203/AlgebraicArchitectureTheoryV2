import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartAmbient
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFill
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFillMap
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartModels
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMoving
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMovingTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartOver
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRelations
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRepresent
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRepresentTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartResidual
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartResidualLaw
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartVanish

/-! # Kernel audit for the chart of moving edges and law equations -/

namespace SHIGURE.AxiomAudit.Part4ChartRelative

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Constants.ambientEquiv,
  SHIGURE.AffineReduction.Core.Constants.universalFamily,
  SHIGURE.AffineReduction.Core.Constants.atFamily,
  SHIGURE.AffineReduction.Core.Constants.atFamily_apply,
  SHIGURE.AffineReduction.Core.Constants.fill_apply_of_mem,
  SHIGURE.AffineReduction.Core.Constants.fill_apply_of_notMem,
  SHIGURE.AffineReduction.Core.Constants.operations,
  SHIGURE.AffineReduction.Core.Constants.values_operations,
  SHIGURE.AffineReduction.Core.Constants.fill_record,
  SHIGURE.AffineReduction.Core.Constants.record_operations,
  SHIGURE.AffineReduction.Core.Constants.edgeEquiv,
  SHIGURE.AffineReduction.Core.Constants.fill_map,
  SHIGURE.AffineReduction.Core.Constants.ambient_map,
  SHIGURE.AffineReduction.Core.Constants.model,
  SHIGURE.AffineReduction.Core.Constants.atFamily_le,
  SHIGURE.AffineReduction.Core.Constants.realizeModel,
  SHIGURE.AffineReduction.Core.Constants.realizeModel_comp,
  SHIGURE.AffineReduction.Core.Constants.over,
  SHIGURE.AffineReduction.Core.Constants.Extensions,
  SHIGURE.AffineReduction.Core.Constants.Moving,
  SHIGURE.AffineReduction.Core.Constants.Ambient,
  SHIGURE.AffineReduction.Core.Constants.record,
  SHIGURE.AffineReduction.Core.Constants.fill,
  SHIGURE.AffineReduction.Test.MovingChart.layout,
  SHIGURE.AffineReduction.Test.MovingChart.fixed,
  SHIGURE.AffineReduction.Test.MovingChart.given,
  SHIGURE.AffineReduction.Test.MovingChart.recovered,
  SHIGURE.AffineReduction.Test.MovingChart.cannot_erase,
  SHIGURE.AffineReduction.Core.Constants.over_map,
  SHIGURE.AffineReduction.Core.Constants.over_edge,
  SHIGURE.AffineReduction.Core.Constants.over_face,
  SHIGURE.AffineReduction.Core.Constants.Equation,
  SHIGURE.AffineReduction.Core.Constants.formula,
  SHIGURE.AffineReduction.Core.Constants.relations,
  SHIGURE.AffineReduction.Core.Constants.Ring,
  SHIGURE.AffineReduction.Core.Constants.project,
  SHIGURE.AffineReduction.Core.Constants.formula_apply,
  SHIGURE.AffineReduction.Core.Constants.represent,
  SHIGURE.AffineReduction.Core.Constants.represent_map,
  SHIGURE.AffineReduction.Test.MovingChart.adjusted,
  SHIGURE.AffineReduction.Test.MovingChart.kept,
  SHIGURE.AffineReduction.Test.MovingChart.valid,
  SHIGURE.AffineReduction.Test.MovingChart.fails,
  SHIGURE.AffineReduction.Test.MovingChart.works,
  SHIGURE.AffineReduction.Core.Constants.polynomialDefect,
  SHIGURE.AffineReduction.Core.Constants.eval_edges,
  SHIGURE.AffineReduction.Core.Constants.eval_defect,
  SHIGURE.AffineReduction.Core.Constants.fixed_zero,
  SHIGURE.AffineReduction.Core.Constants.polynomial_fixed,
  SHIGURE.AffineReduction.Core.Constants.polynomial_closed,
  SHIGURE.AffineReduction.Core.Constants.Models,
  SHIGURE.AffineReduction.Core.Constants.relations_iff,
  SHIGURE.AffineReduction.Core.Constants.project_le
]

end SHIGURE.AxiomAudit.Part4ChartRelative

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChartRelative
