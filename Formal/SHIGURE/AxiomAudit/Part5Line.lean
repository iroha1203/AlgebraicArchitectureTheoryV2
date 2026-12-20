import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.LineAct
import Formal.SHIGURE.Part5.Geometry.LineCoordinate
import Formal.SHIGURE.Part5.Geometry.LineDiagnostic
import Formal.SHIGURE.Part5.Geometry.LineIdeal
import Formal.SHIGURE.Part5.Geometry.LineIndicator
import Formal.SHIGURE.Part5.Geometry.LineInput
import Formal.SHIGURE.Part5.Geometry.LineLaw
import Formal.SHIGURE.Part5.Geometry.LinePolynomial
import Formal.SHIGURE.Part5.Geometry.LineRead
import Formal.SHIGURE.Part5.Geometry.LineRealization
import Formal.SHIGURE.Part5.Geometry.LineRing
import Formal.SHIGURE.Part5.Geometry.LineScheme
import Formal.SHIGURE.Part5.Geometry.LineTest

/-! # 定理D.3 の生成元付き階数一の実現の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Line

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Line.expand_act,
  SHIGURE.Diagnostic.Line.variableOf,
  SHIGURE.Diagnostic.Line.unselected_empty,
  SHIGURE.Diagnostic.Line.variableEquiv,
  SHIGURE.Diagnostic.Line.variableEquiv_symm,
  SHIGURE.Diagnostic.Line.scalar_assignment,
  SHIGURE.Diagnostic.Line.diagnostic,
  SHIGURE.Diagnostic.Line.diagnostic_eq,
  SHIGURE.Diagnostic.Line.fiber,
  SHIGURE.Diagnostic.Line.fiber_eq,
  SHIGURE.Diagnostic.Line.onRealizations,
  SHIGURE.Diagnostic.Line.onRealizationsIso,
  SHIGURE.Diagnostic.Line.scalar_universal,
  SHIGURE.Diagnostic.Line.chartResidual_law,
  SHIGURE.Diagnostic.Line.chartLawIdeal_eq_span,
  SHIGURE.Diagnostic.Line.indicatorFiber,
  SHIGURE.Diagnostic.Line.indicatorFiberIso,
  SHIGURE.Diagnostic.Line.indicatorFiberEquiv,
  SHIGURE.Diagnostic.Line.subsingleton_indicatorFiber,
  SHIGURE.Diagnostic.Line.signature,
  SHIGURE.Diagnostic.Line.rank,
  SHIGURE.Diagnostic.Line.chart,
  SHIGURE.Diagnostic.Line.Term,
  SHIGURE.Diagnostic.Line.act,
  SHIGURE.Diagnostic.Line.coord,
  SHIGURE.Diagnostic.Line.scalar,
  SHIGURE.Diagnostic.Line.scalar_smul,
  SHIGURE.Diagnostic.Line.residual_law,
  SHIGURE.Diagnostic.Line.holds_iff,
  SHIGURE.Diagnostic.Line.exists_term,
  SHIGURE.Diagnostic.Line.term,
  SHIGURE.Diagnostic.Line.expand_term,
  SHIGURE.Diagnostic.Line.law,
  SHIGURE.Diagnostic.Line.presentation,
  SHIGURE.Diagnostic.Line.expression,
  SHIGURE.Diagnostic.Line.expression_eval,
  SHIGURE.Diagnostic.Line.eq_iff_sub_mem,
  SHIGURE.Diagnostic.Line.expression_eval_eq,
  SHIGURE.Diagnostic.Line.readout,
  SHIGURE.Diagnostic.Line.readout_eq,
  SHIGURE.Diagnostic.Line.map_readout,
  SHIGURE.Diagnostic.Line.realizationEquiv,
  SHIGURE.Diagnostic.Line.realizationEquiv_apply,
  SHIGURE.Diagnostic.Line.realizationEquiv_natural,
  SHIGURE.Diagnostic.Line.scalar_realizationEquiv,
  SHIGURE.Diagnostic.Line.termCoefficient_realizationEquiv,
  SHIGURE.Diagnostic.Line.chartRingEquiv,
  SHIGURE.Diagnostic.Line.chartRingEquiv_chartQuotient,
  SHIGURE.Diagnostic.Line.chartRingEquiv_chartGenerator,
  SHIGURE.Diagnostic.Line.finiteSort,
  SHIGURE.Diagnostic.Line.chart_eq,
  SHIGURE.Diagnostic.Line.inclusionIso,
  SHIGURE.Diagnostic.Line.schemeIso,
  SHIGURE.Diagnostic.Line.schemeIso_inv_left,
  SHIGURE.Diagnostic.Line.square,
  SHIGURE.Diagnostic.Line.square_iff,
  SHIGURE.Diagnostic.Line.holds_epsilon,
  SHIGURE.Diagnostic.Line.not_holds_one
]

end SHIGURE.AxiomAudit.Part5Line

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Line
