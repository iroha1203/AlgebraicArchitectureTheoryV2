import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.IndicatorActive
import Formal.SHIGURE.Part5.Geometry.IndicatorCells
import Formal.SHIGURE.Part5.Geometry.IndicatorCycle
import Formal.SHIGURE.Part5.Geometry.IndicatorDimension
import Formal.SHIGURE.Part5.Geometry.IndicatorFiber
import Formal.SHIGURE.Part5.Geometry.IndicatorFull
import Formal.SHIGURE.Part5.Geometry.IndicatorIntegral
import Formal.SHIGURE.Part5.Geometry.IndicatorPeriods
import Formal.SHIGURE.Part5.Geometry.IndicatorRead
import Formal.SHIGURE.Part5.Geometry.IndicatorTest

/-! # 補題D.2 の局所閉集合の指示関数の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Indicator

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Indicator.zeroLabel,
  SHIGURE.Diagnostic.Indicator.eq_zeroLabel,
  SHIGURE.Diagnostic.Indicator.active_zeroLabel_iff,
  SHIGURE.Diagnostic.Indicator.exists_active_iff,
  SHIGURE.Diagnostic.Indicator.activeEquiv,
  SHIGURE.Diagnostic.Indicator.count,
  SHIGURE.Diagnostic.Indicator.count_eq,
  SHIGURE.Diagnostic.Indicator.Vertex,
  SHIGURE.Diagnostic.Indicator.Edge,
  SHIGURE.Diagnostic.Indicator.Face,
  SHIGURE.Diagnostic.Indicator.cells,
  SHIGURE.Diagnostic.Indicator.Source,
  SHIGURE.Diagnostic.Indicator.atVertex,
  SHIGURE.Diagnostic.Indicator.some_mem,
  SHIGURE.Diagnostic.Indicator.none_mem,
  SHIGURE.Diagnostic.Indicator.support,
  SHIGURE.Diagnostic.Indicator.mono,
  SHIGURE.Diagnostic.Indicator.vertex_incident,
  SHIGURE.Diagnostic.Indicator.isEmpty_visible_faces,
  SHIGURE.Diagnostic.Indicator.cycleEquiv,
  SHIGURE.Diagnostic.Indicator.cycleEquiv_s,
  SHIGURE.Diagnostic.Indicator.cycleEquiv_t,
  SHIGURE.Diagnostic.Indicator.valueAt,
  SHIGURE.Diagnostic.Indicator.fiberPeriods,
  SHIGURE.Diagnostic.Indicator.fiberEquiv,
  SHIGURE.Diagnostic.Indicator.subsingleton_fiber,
  SHIGURE.Diagnostic.Indicator.finrank_fiber,
  SHIGURE.Diagnostic.Indicator.evalAt_read,
  SHIGURE.Diagnostic.Indicator.eval_iff_ker,
  SHIGURE.Diagnostic.Indicator.point_ideal_eq_ker,
  SHIGURE.Diagnostic.Indicator.ker_iff_point,
  SHIGURE.Diagnostic.Indicator.fiber,
  SHIGURE.Diagnostic.Indicator.fiberIso,
  SHIGURE.Diagnostic.Indicator.exists_primitive_of_full,
  SHIGURE.Diagnostic.Indicator.period,
  SHIGURE.Diagnostic.Indicator.period_apply,
  SHIGURE.Diagnostic.Indicator.period_surjective,
  SHIGURE.Diagnostic.Indicator.exists_primitive_iff,
  SHIGURE.Diagnostic.Indicator.periods,
  SHIGURE.Diagnostic.Indicator.periods_apply,
  SHIGURE.Diagnostic.Indicator.periods_surjective,
  SHIGURE.Diagnostic.Indicator.ker_classOf,
  SHIGURE.Diagnostic.Indicator.periodEquiv,
  SHIGURE.Diagnostic.Indicator.periodEquiv_apply,
  SHIGURE.Diagnostic.Indicator.readings,
  SHIGURE.Diagnostic.Indicator.diagram,
  SHIGURE.Diagnostic.Indicator.Value,
  SHIGURE.Diagnostic.Indicator.Active,
  SHIGURE.Diagnostic.Indicator.seen_iff,
  SHIGURE.Diagnostic.Indicator.read,
  SHIGURE.Diagnostic.Indicator.read_none,
  SHIGURE.Diagnostic.Indicator.read_some,
  SHIGURE.Diagnostic.Indicator.read_zero,
  SHIGURE.Diagnostic.Indicator.read_succ,
  SHIGURE.Diagnostic.Indicator.testRead,
  SHIGURE.Diagnostic.Indicator.sample,
  SHIGURE.Diagnostic.Indicator.testLabel,
  SHIGURE.Diagnostic.Indicator.active_one,
  SHIGURE.Diagnostic.Indicator.inactive_zero,
  SHIGURE.Diagnostic.Indicator.testFiberIso
]

end SHIGURE.AxiomAudit.Part5Indicator

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Indicator
