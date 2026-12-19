import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedActual
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedBase
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedCoker
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedEdge
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedEven
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedQuot
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedResidual
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTest
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTorsor
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedZero

/-! # 定理16.20 と例16.21 の指定解と残差の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Specified

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Specified.compatible,
  SHIGURE.Diagnostic.Specified.actual_iff,
  SHIGURE.Diagnostic.Specified.actual_execute,
  SHIGURE.Diagnostic.Specified.ordinary,
  SHIGURE.Diagnostic.Specified.actual_residual_iff,
  SHIGURE.Diagnostic.Specified.Solutions,
  SHIGURE.Diagnostic.Specified.marked,
  SHIGURE.Diagnostic.Specified.marked_apply,
  SHIGURE.Diagnostic.Specified.obstruction,
  SHIGURE.Diagnostic.Specified.obstruction_eq_classOf,
  SHIGURE.Diagnostic.Specified.solution_d,
  SHIGURE.Diagnostic.Specified.Edge.hZeroEquiv,
  SHIGURE.Diagnostic.Specified.Edge.hZeroEquiv_classOf,
  SHIGURE.Diagnostic.Specified.Edge.hZeroEquiv_homologyMap,
  SHIGURE.Diagnostic.Specified.Edge.hZeroEquiv_range,
  SHIGURE.Diagnostic.Specified.Edge.cokerEquiv,
  SHIGURE.Diagnostic.Specified.Edge.cokerEquiv_π,
  SHIGURE.Diagnostic.Specified.Edge.cokerEquiv_residual,
  SHIGURE.Diagnostic.Specified.Edge.diff,
  SHIGURE.Diagnostic.Specified.Edge.diff_apply,
  SHIGURE.Diagnostic.Specified.Edge.short,
  SHIGURE.Diagnostic.Specified.Edge.complex,
  SHIGURE.Diagnostic.Specified.Edge.d_zero,
  SHIGURE.Diagnostic.Specified.Edge.changeCoeff,
  SHIGURE.Diagnostic.Specified.Edge.compare,
  SHIGURE.Diagnostic.Specified.Edge.compare_zero,
  SHIGURE.Diagnostic.Specified.Edge.compare_one,
  SHIGURE.Diagnostic.Specified.Edge.compatible,
  SHIGURE.Diagnostic.Specified.Edge.threes,
  SHIGURE.Diagnostic.Specified.Edge.odd_impossible,
  SHIGURE.Diagnostic.Specified.Edge.twiceKerEquiv,
  SHIGURE.Diagnostic.Specified.Edge.twiceKerEquiv_apply,
  SHIGURE.Diagnostic.Specified.Edge.evenTorsor,
  SHIGURE.Diagnostic.Specified.Edge.evenTorsor_vadd_val,
  SHIGURE.Diagnostic.Specified.Edge.even_swap,
  SHIGURE.Diagnostic.Specified.Edge.even_solutions,
  SHIGURE.Diagnostic.Specified.Edge.range_rational,
  SHIGURE.Diagnostic.Specified.Edge.rationalCokerEquiv,
  SHIGURE.Diagnostic.Specified.Edge.rationalCokerEquiv_residual,
  SHIGURE.Diagnostic.Specified.Edge.half_residual_ne_zero,
  SHIGURE.Diagnostic.Specified.Edge.half_class_ne_zero,
  SHIGURE.Diagnostic.Specified.Edge.twiceCokerEquiv,
  SHIGURE.Diagnostic.Specified.Edge.twiceCokerEquiv_residual,
  SHIGURE.Diagnostic.Specified.Edge.odd_residual_ne_zero,
  SHIGURE.Diagnostic.Specified.residualCocycle,
  SHIGURE.Diagnostic.Specified.residualCocycle_val,
  SHIGURE.Diagnostic.Specified.residual,
  SHIGURE.Diagnostic.Specified.residual_eq,
  SHIGURE.Diagnostic.Specified.marked_sub_inr,
  SHIGURE.Diagnostic.Specified.low_f_residual,
  SHIGURE.Diagnostic.Specified.residual_independent,
  SHIGURE.Diagnostic.Specified.residual_eq_zero_iff,
  SHIGURE.Diagnostic.Specified.Edge.rational,
  SHIGURE.Diagnostic.Specified.Edge.twice,
  SHIGURE.Diagnostic.Specified.Edge.half_impossible,
  SHIGURE.Diagnostic.Specified.Edge.ones,
  SHIGURE.Diagnostic.Specified.Edge.even_zero,
  SHIGURE.Diagnostic.Specified.zeroEquiv,
  SHIGURE.Diagnostic.Specified.zeroEquiv_apply,
  SHIGURE.Diagnostic.Specified.classOf_mem_ker_iff,
  SHIGURE.Diagnostic.Specified.kerEquiv,
  SHIGURE.Diagnostic.Specified.kerEquiv_apply,
  SHIGURE.Diagnostic.Specified.kerEquiv_symm_apply,
  SHIGURE.Diagnostic.Specified.torsor,
  SHIGURE.Diagnostic.Specified.torsor_vadd_val,
  SHIGURE.Diagnostic.Specified.torsor_vadd_kerEquiv_val,
  SHIGURE.Diagnostic.Specified.torsor_vsub_val,
  SHIGURE.Diagnostic.Specified.obstruction_eq_zero_iff_exists,
  SHIGURE.Diagnostic.Specified.obstruction_eq_zero_iff
]

end SHIGURE.AxiomAudit.Part5Specified

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Specified
