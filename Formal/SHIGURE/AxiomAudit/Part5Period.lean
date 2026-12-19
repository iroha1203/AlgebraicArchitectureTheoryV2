import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.PeriodAdjoint
import Formal.SHIGURE.Part5.Diagnostics.PeriodChain
import Formal.SHIGURE.Part5.Diagnostics.PeriodComparison
import Formal.SHIGURE.Part5.Diagnostics.PeriodDual
import Formal.SHIGURE.Part5.Diagnostics.PeriodExtension
import Formal.SHIGURE.Part5.Diagnostics.PeriodKernel
import Formal.SHIGURE.Part5.Diagnostics.PeriodPair
import Formal.SHIGURE.Part5.Diagnostics.PeriodPerfect
import Formal.SHIGURE.Part5.Diagnostics.PeriodPlane
import Formal.SHIGURE.Part5.Diagnostics.PeriodPlaneSpan
import Formal.SHIGURE.Part5.Diagnostics.PeriodSpan
import Formal.SHIGURE.Part5.Diagnostics.PeriodTriangle

/-! # 第16章 §16.6 の双対評価の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Period

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Period.dualChainMap_id,
  SHIGURE.Diagnostic.Period.dualChainMap_comp,
  SHIGURE.Diagnostic.Period.adjoint,
  SHIGURE.Diagnostic.chainCyclesIso,
  SHIGURE.Diagnostic.chainCyclesIso_inv_iCycles,
  SHIGURE.Diagnostic.chainHomologyIso,
  SHIGURE.Diagnostic.chainClass,
  SHIGURE.Diagnostic.chainHomologyIso_chainClass,
  SHIGURE.Diagnostic.chainClass_surjective,
  SHIGURE.Diagnostic.chainClass_eq_zero_iff,
  SHIGURE.Diagnostic.mapCycle,
  SHIGURE.Diagnostic.mapCycle_val,
  SHIGURE.Diagnostic.homologyMap_chainClass,
  SHIGURE.Diagnostic.Input.period_perfect,
  SHIGURE.Diagnostic.Input.period_adjoint,
  SHIGURE.Diagnostic.Input.period_natural,
  SHIGURE.Diagnostic.Period.dualChain,
  SHIGURE.Diagnostic.Period.dualChain_d_apply,
  SHIGURE.Diagnostic.Period.dualChainMap,
  SHIGURE.Diagnostic.Period.dualChainMap_apply,
  SHIGURE.Diagnostic.Period.flip_surjective,
  SHIGURE.Diagnostic.Period.classOf_eq_zero_iff_forall_eval,
  SHIGURE.Diagnostic.Period.eq_zero_iff_forall_pairing,
  SHIGURE.Diagnostic.Period.pairing_injective,
  SHIGURE.Diagnostic.Period.flip_injective,
  SHIGURE.Diagnostic.Period.Closed,
  SHIGURE.Diagnostic.Period.Cycle,
  SHIGURE.Diagnostic.Period.eval,
  SHIGURE.Diagnostic.Period.eval_apply,
  SHIGURE.Diagnostic.Period.eval_boundary,
  SHIGURE.Diagnostic.Period.boundary_eval,
  SHIGURE.Diagnostic.Period.pairing,
  SHIGURE.Diagnostic.Period.pairing_class,
  SHIGURE.Diagnostic.Period.dualHomologyEquiv,
  SHIGURE.Diagnostic.Period.dualHomologyEquiv_apply,
  SHIGURE.Diagnostic.Period.perfect,
  SHIGURE.Diagnostic.Period.Plane.complex,
  SHIGURE.Diagnostic.Period.Plane.finite_X,
  SHIGURE.Diagnostic.Period.Plane.coordinates,
  SHIGURE.Diagnostic.Period.Plane.coordinates_classOf,
  SHIGURE.Diagnostic.Period.Plane.cycle,
  SHIGURE.Diagnostic.Period.Plane.pairing_cycle,
  SHIGURE.Diagnostic.Period.Plane.first,
  SHIGURE.Diagnostic.Period.Plane.second,
  SHIGURE.Diagnostic.Period.Plane.pairing_first,
  SHIGURE.Diagnostic.Period.Plane.pairing_second,
  SHIGURE.Diagnostic.Period.Plane.first_misses_second,
  SHIGURE.Diagnostic.Period.Plane.eq_zero_iff_both,
  SHIGURE.Diagnostic.Period.Plane.first_not_spanning,
  SHIGURE.Diagnostic.Period.Plane.both_spanning,
  SHIGURE.Diagnostic.Period.separates_iff_span,
  SHIGURE.Diagnostic.Period.triangleCycle,
  SHIGURE.Diagnostic.Period.triangle_pair,
  SHIGURE.Diagnostic.Period.triangle_detect,
  SHIGURE.Diagnostic.Period.triangle_comparison
]

end SHIGURE.AxiomAudit.Part5Period

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Period
