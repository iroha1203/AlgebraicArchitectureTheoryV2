import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.ScalarAdjoint
import Formal.SHIGURE.Part5.Diagnostics.ScalarCells
import Formal.SHIGURE.Part5.Diagnostics.ScalarClass
import Formal.SHIGURE.Part5.Diagnostics.ScalarCoords
import Formal.SHIGURE.Part5.Diagnostics.ScalarDiagnostic
import Formal.SHIGURE.Part5.Diagnostics.ScalarExact
import Formal.SHIGURE.Part5.Diagnostics.ScalarFive
import Formal.SHIGURE.Part5.Diagnostics.ScalarImage
import Formal.SHIGURE.Part5.Diagnostics.ScalarKernel
import Formal.SHIGURE.Part5.Diagnostics.ScalarRead
import Formal.SHIGURE.Part5.Diagnostics.ScalarResidual
import Formal.SHIGURE.Part5.Diagnostics.ScalarRestore
import Formal.SHIGURE.Part5.Diagnostics.ScalarSquare
import Formal.SHIGURE.Part5.Diagnostics.ScalarTest
import Formal.SHIGURE.Part5.Diagnostics.ScalarTranspose

/-! # 系16.16a の係数拡大と五条件同値の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ScalarExtension

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Hodge.adjoint_differential_comm,
  SHIGURE.Diagnostic.Input.comparison_adjoint_comm,
  SHIGURE.Diagnostic.Scalar.expandV,
  SHIGURE.Diagnostic.Scalar.expandV_tmul,
  SHIGURE.Diagnostic.Scalar.expandE,
  SHIGURE.Diagnostic.Scalar.expandE_tmul,
  SHIGURE.Diagnostic.Scalar.expandF,
  SHIGURE.Diagnostic.Scalar.expandF_tmul,
  SHIGURE.Diagnostic.Scalar.expandH,
  SHIGURE.Diagnostic.Scalar.expandH_apply,
  SHIGURE.Diagnostic.Scalar.expandH_tmul,
  SHIGURE.Diagnostic.Scalar.expandH_one_eq_zero_iff,
  SHIGURE.Diagnostic.Scalar.coords,
  SHIGURE.Diagnostic.Scalar.coords_tmul,
  SHIGURE.Diagnostic.Scalar.reading,
  SHIGURE.Diagnostic.Scalar.reading_val,
  SHIGURE.Diagnostic.Scalar.reading_class,
  SHIGURE.Diagnostic.Scalar.expandH_diag,
  SHIGURE.Diagnostic.Scalar.diag_eq_zero_iff_rational,
  SHIGURE.Diagnostic.Scalar.toClosed,
  SHIGURE.Diagnostic.Scalar.toClosed_apply,
  SHIGURE.Diagnostic.Scalar.exact_classOf,
  SHIGURE.Diagnostic.Scalar.exact_tensor,
  SHIGURE.Diagnostic.Scalar.surjective_tensor,
  SHIGURE.Diagnostic.Scalar.all_periods_iff,
  SHIGURE.Diagnostic.Scalar.five_conditions,
  SHIGURE.Diagnostic.Scalar.expand_toClosed,
  SHIGURE.Diagnostic.Scalar.expand_range,
  SHIGURE.Diagnostic.Scalar.expand_zero_iff,
  SHIGURE.Diagnostic.Scalar.expandKer,
  SHIGURE.Diagnostic.Scalar.expandKer_tmul,
  SHIGURE.Diagnostic.Scalar.expand_readVertex,
  SHIGURE.Diagnostic.Scalar.expand_readEdge,
  SHIGURE.Diagnostic.Scalar.expanded_pulse,
  SHIGURE.Diagnostic.Scalar.expanded_balanced,
  SHIGURE.Diagnostic.Scalar.magnitude,
  SHIGURE.Diagnostic.Scalar.magnitude_eq,
  SHIGURE.Diagnostic.Scalar.magnitude_isLeast,
  SHIGURE.Diagnostic.Scalar.integer_bound,
  SHIGURE.Diagnostic.Scalar.magnitude_eq_zero_iff,
  SHIGURE.Diagnostic.Scalar.execute_of_magnitude_eq_zero,
  SHIGURE.Diagnostic.Scalar.magnitude_eq_zero_iff_repair,
  SHIGURE.Diagnostic.Scalar.expand_zero,
  SHIGURE.Diagnostic.Scalar.expand_one,
  SHIGURE.Diagnostic.Scalar.triangle_magnitude,
  SHIGURE.Diagnostic.Scalar.pulse_bound,
  SHIGURE.Diagnostic.Scalar.triangle_repair,
  SHIGURE.Diagnostic.Scalar.hidden_failure,
  SHIGURE.Diagnostic.Input.toMatrix_dualComparison,
  SHIGURE.Diagnostic.Input.visibleBasis,
  SHIGURE.Diagnostic.Input.visibleBasis_repr,
  SHIGURE.Diagnostic.Input.visibleBasis_apply,
  SHIGURE.Diagnostic.Input.visibleBasis_option,
  SHIGURE.Diagnostic.Input.toMatrix_dualComparison_zero,
  SHIGURE.Diagnostic.Input.toMatrix_dualComparison_one,
  SHIGURE.Diagnostic.Input.toMatrix_dualComparison_two,
  SHIGURE.Diagnostic.Input.toMatrix_dualComparison_one_of_none,
  SHIGURE.Diagnostic.Input.toMatrix_dualComparison_two_of_none
]

end SHIGURE.AxiomAudit.Part5ScalarExtension

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ScalarExtension
