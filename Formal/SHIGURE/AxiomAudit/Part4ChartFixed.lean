import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedEval
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedNames
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedRead
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedRelations
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedRing
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedRingTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedVanish
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPolynomial

/-! # Kernel audit for the fixed coefficient ring of the affine chart -/

namespace SHIGURE.AxiomAudit.Part4ChartFixed

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Constants.rawEquiv,
  SHIGURE.AffineReduction.Core.Constants.Name,
  SHIGURE.AffineReduction.Core.Constants.FreeRing,
  SHIGURE.AffineReduction.Core.Constants.entries,
  SHIGURE.AffineReduction.Core.Constants.assign,
  SHIGURE.AffineReduction.Core.Constants.generic,
  SHIGURE.AffineReduction.Core.Constants.kills,
  SHIGURE.AffineReduction.Core.Constants.point,
  SHIGURE.AffineReduction.Core.Constants.recover,
  SHIGURE.AffineReduction.Core.Constants.unique,
  SHIGURE.AffineReduction.Core.Constants.coordinates,
  SHIGURE.AffineReduction.Core.Constants.coordinate_map,
  SHIGURE.AffineReduction.Core.Constants.coordinate_generic,
  SHIGURE.AffineReduction.Core.Constants.equations,
  SHIGURE.AffineReduction.Core.Constants.defect_entry,
  SHIGURE.AffineReduction.Core.Constants.script_entry,
  SHIGURE.AffineReduction.Core.Constants.ideal,
  SHIGURE.AffineReduction.Core.Constants.FixedRing,
  SHIGURE.AffineReduction.Core.Constants.quotient,
  SHIGURE.AffineReduction.Core.Constants.universal,
  SHIGURE.AffineReduction.Core.Constants.universal_valid,
  SHIGURE.AffineReduction.Test.FixedChart.has_point,
  SHIGURE.AffineReduction.Test.FixedChart.no_point,
  SHIGURE.AffineReduction.Core.Constants.vanish_iff,
  SHIGURE.AffineReduction.Chart.Poly,
  SHIGURE.AffineReduction.Chart.variableAt,
  SHIGURE.AffineReduction.Chart.substitute,
  SHIGURE.AffineReduction.Chart.substitute_apply,
  SHIGURE.AffineReduction.Chart.determined
]

end SHIGURE.AxiomAudit.Part4ChartFixed

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChartFixed
