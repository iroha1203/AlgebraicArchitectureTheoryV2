import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasis
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasisTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartChange
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartChangeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstantMap
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstantValid
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstants
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstantsTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFactors
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartInverse
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLinearFace
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLinearTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPath
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartSpecialize
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartSpecified
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartWrite

/-! # Kernel audit for coordinates and constants for the affine chart -/

namespace SHIGURE.AxiomAudit.Part4ChartData

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Chart.basis,
  SHIGURE.AffineReduction.Chart.read,
  SHIGURE.AffineReduction.Chart.read_pure,
  SHIGURE.AffineReduction.Chart.read_map,
  SHIGURE.AffineReduction.Test.erased,
  SHIGURE.AffineReduction.Core.Change,
  SHIGURE.AffineReduction.Core.Change.edges,
  SHIGURE.AffineReduction.Core.Change.faces,
  SHIGURE.AffineReduction.Core.Change.carry,
  SHIGURE.AffineReduction.Core.Change.ofLinear,
  SHIGURE.AffineReduction.Test.reduction,
  SHIGURE.AffineReduction.Test.transported_zero,
  SHIGURE.AffineReduction.Test.transported_ne,
  SHIGURE.AffineReduction.Core.Change.edges_apply,
  SHIGURE.AffineReduction.Core.Change.faces_apply,
  SHIGURE.AffineReduction.Core.Constants.pad_apply_of_notMem,
  SHIGURE.AffineReduction.Core.Constants.map,
  SHIGURE.AffineReduction.Core.Constants.map_pad,
  SHIGURE.AffineReduction.Core.Constants.map_defect,
  SHIGURE.AffineReduction.Core.Constants.map_coherent,
  SHIGURE.AffineReduction.Core.Constants.ext,
  SHIGURE.AffineReduction.Core.Constants.map_id,
  SHIGURE.AffineReduction.Core.Constants.map_map,
  SHIGURE.AffineReduction.Core.Constants.valid_map,
  SHIGURE.AffineReduction.Core.Constants,
  SHIGURE.AffineReduction.Core.Constants.pad,
  SHIGURE.AffineReduction.Core.Constants.pad_apply,
  SHIGURE.AffineReduction.Core.Constants.defect,
  SHIGURE.AffineReduction.Core.Constants.Valid,
  SHIGURE.AffineReduction.Core.Constants.defect_eq,
  SHIGURE.AffineReduction.Test.FixedChart.fixedPath,
  SHIGURE.AffineReduction.Test.FixedChart.data,
  SHIGURE.AffineReduction.Test.FixedChart.accepted,
  SHIGURE.AffineReduction.Test.FixedChart.rejected,
  SHIGURE.AffineReduction.Core.Change.onModule,
  SHIGURE.AffineReduction.Core.Change.evaluate,
  SHIGURE.AffineReduction.Core.Change.realize,
  SHIGURE.AffineReduction.Chart.targetBasis,
  SHIGURE.AffineReduction.Chart.determinant,
  SHIGURE.AffineReduction.Chart.inverse,
  SHIGURE.AffineReduction.Chart.determinant_inverse,
  SHIGURE.AffineReduction.Chart.mapped_inverse,
  SHIGURE.AffineReduction.Core.aligned_iff,
  SHIGURE.AffineReduction.Core.linearEntry,
  SHIGURE.AffineReduction.Core.linear_iff,
  SHIGURE.AffineReduction.Test.binary_aligned,
  SHIGURE.AffineReduction.Test.after_reduction,
  SHIGURE.AffineReduction.Test.inverse_survives,
  SHIGURE.AffineReduction.Core.Change.accumulate,
  SHIGURE.AffineReduction.Core.Change.d0,
  SHIGURE.AffineReduction.Core.Change.d1,
  SHIGURE.AffineReduction.Core.Change.weight,
  SHIGURE.AffineReduction.Core.Change.replay,
  SHIGURE.AffineReduction.Core.Change.d2,
  SHIGURE.AffineReduction.Core.linearEntry_map,
  SHIGURE.AffineReduction.Core.aligned_map,
  SHIGURE.AffineReduction.Core.Source.constants,
  SHIGURE.AffineReduction.Core.Source.constants_valid,
  SHIGURE.AffineReduction.Chart.write_map,
  SHIGURE.AffineReduction.Chart.read_zero_iff,
  SHIGURE.AffineReduction.Chart.faithful
]

end SHIGURE.AxiomAudit.Part4ChartData

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChartData
