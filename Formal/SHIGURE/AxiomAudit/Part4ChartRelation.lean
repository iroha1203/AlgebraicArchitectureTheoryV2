import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartCycleTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartEvaluate
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFunctional
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFunctionalTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartIdealClosed
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartIdealCycle
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartIdealData
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMember
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRead
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRestriction

/-! # Kernel audit for universal face defects and conormal functionals -/

namespace SHIGURE.AxiomAudit.Part4ChartRelation

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Test.MovingChart.nonzero_polynomial,
  SHIGURE.AffineReduction.Test.MovingChart.detected,
  SHIGURE.AffineReduction.Test.MovingChart.erased,
  SHIGURE.AffineReduction.Core.Constants.evaluate,
  SHIGURE.AffineReduction.Core.Constants.evaluate_fixed,
  SHIGURE.AffineReduction.Core.Constants.evaluate_closed,
  SHIGURE.AffineReduction.Core.Constants.evaluate_entry,
  SHIGURE.AffineReduction.Relation.output,
  SHIGURE.AffineReduction.Relation.readFunctional,
  SHIGURE.AffineReduction.Relation.Test.ideal,
  SHIGURE.AffineReduction.Relation.Test.equation,
  SHIGURE.AffineReduction.Relation.Test.origin,
  SHIGURE.AffineReduction.Relation.Test.detects,
  SHIGURE.AffineReduction.Core.Constants.include_injective,
  SHIGURE.AffineReduction.Core.Constants.ideal_relative,
  SHIGURE.AffineReduction.Core.Constants.ideal_closed,
  SHIGURE.AffineReduction.Core.Constants.toCycles,
  SHIGURE.AffineReduction.Core.Constants.toCycles_apply,
  SHIGURE.AffineReduction.Core.Constants.includeIdeal,
  SHIGURE.AffineReduction.Core.Constants.entry,
  SHIGURE.AffineReduction.Core.Constants.idealFaces,
  SHIGURE.AffineReduction.Core.Constants.idealFaces_entry,
  SHIGURE.AffineReduction.Core.Constants.recover_faces,
  SHIGURE.AffineReduction.Relation.member,
  SHIGURE.AffineReduction.Relation.narrow,
  SHIGURE.AffineReduction.Relation.functional,
  SHIGURE.AffineReduction.Relation.read_residual,
  SHIGURE.AffineReduction.Relation.restrict,
  SHIGURE.AffineReduction.Relation.restrict_map
]

end SHIGURE.AxiomAudit.Part4ChartRelation

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChartRelation
