import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.IntegralCells
import Formal.SHIGURE.Part5.Diagnostics.IntegralComparison
import Formal.SHIGURE.Part5.Diagnostics.IntegralMetric
import Formal.SHIGURE.Part5.Diagnostics.IntegralRational
import Formal.SHIGURE.Part5.Diagnostics.IntegralVisible
import Formal.SHIGURE.Part5.Operations.IntegralCast
import Formal.SHIGURE.Part5.Operations.IntegralComponents
import Formal.SHIGURE.Part5.Operations.IntegralExtend
import Formal.SHIGURE.Part5.Operations.IntegralRaised
import Formal.SHIGURE.Part5.Operations.IntegralRead
import Formal.SHIGURE.Part5.Operations.IntegralTest

/-! # 構成16.28 の整数診断と関係成分比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5IntegralDiagnostic

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Input.toMatrix_integerComparison_zero,
  SHIGURE.Diagnostic.Input.toMatrix_integerComparison_one,
  SHIGURE.Diagnostic.Input.toMatrix_integerComparison_two,
  SHIGURE.Diagnostic.Input.comparison_reflects_iff,
  SHIGURE.Diagnostic.Input.visibleMetric,
  SHIGURE.Diagnostic.Input.visible_class_zero_iff,
  SHIGURE.Diagnostic.Input.rationalCoords,
  SHIGURE.Diagnostic.Input.rationalCoords_tmul,
  SHIGURE.Diagnostic.Input.rationalCoords_comp_baseChange,
  SHIGURE.Diagnostic.Input.visibleBases,
  SHIGURE.Diagnostic.Input.visible_finite_free,
  SHIGURE.Diagnostic.Operation.cast,
  SHIGURE.Diagnostic.Operation.cast_vertex,
  SHIGURE.Diagnostic.Operation.cast_edge,
  SHIGURE.Diagnostic.Operation.cast_face,
  SHIGURE.Diagnostic.Operation.F_comp_cast,
  SHIGURE.Diagnostic.Operation.componentBasis,
  SHIGURE.Diagnostic.Operation.componentBasis_mk,
  SHIGURE.Diagnostic.Operation.readout_componentBasis,
  SHIGURE.Diagnostic.Operation.rationalCoords_comp_F_zero,
  SHIGURE.Diagnostic.Operation.rationalCoords_comp_F_one,
  SHIGURE.Diagnostic.Operation.rationalCoords_comp_F_two,
  SHIGURE.Diagnostic.Operation.raisedCellBasis,
  SHIGURE.Diagnostic.Operation.raisedCellBasis_mk,
  SHIGURE.Diagnostic.Operation.raisedBases,
  SHIGURE.Diagnostic.Operation.raised_finite_free,
  SHIGURE.Diagnostic.Operation.raisedMetric,
  SHIGURE.Diagnostic.Operation.F_reflects_iff,
  SHIGURE.Diagnostic.Operation.Circuit.pulse_basis,
  SHIGURE.Diagnostic.Operation.Circuit.integer_first,
  SHIGURE.Diagnostic.Operation.Circuit.integer_period_test,
  SHIGURE.Diagnostic.Operation.Circuit.rational_period_test
]

end SHIGURE.AxiomAudit.Part5IntegralDiagnostic

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5IntegralDiagnostic
