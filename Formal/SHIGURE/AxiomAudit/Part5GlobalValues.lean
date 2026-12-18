import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.GlobalAgreement
import Formal.SHIGURE.Part5.Transport.GlobalCharts
import Formal.SHIGURE.Part5.Transport.GlobalChoices
import Formal.SHIGURE.Part5.Transport.GlobalCopying
import Formal.SHIGURE.Part5.Transport.GlobalDetection
import Formal.SHIGURE.Part5.Transport.GlobalExample
import Formal.SHIGURE.Part5.Transport.GlobalFamily
import Formal.SHIGURE.Part5.Transport.GlobalFrame
import Formal.SHIGURE.Part5.Transport.GlobalLift
import Formal.SHIGURE.Part5.Transport.GlobalMatch
import Formal.SHIGURE.Part5.Transport.GlobalObservation
import Formal.SHIGURE.Part5.Transport.GlobalPolynomial
import Formal.SHIGURE.Part5.Transport.GlobalRead
import Formal.SHIGURE.Part5.Transport.GlobalTests
import Formal.SHIGURE.Part5.Transport.GlobalTransport

/-! # 第14章 §14.2　層全体での値の輸送の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5GlobalValues

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Exact.Row.specified,
  SHIGURE.Transport.Exact.Row.Match.agreement,
  SHIGURE.Transport.Exact.Row.Match.binding,
  SHIGURE.Transport.Exact.CopyingTest.globalChoices,
  SHIGURE.Transport.Exact.PolynomialTest.globalChoices,
  SHIGURE.Transport.Exact.Row.Match.original,
  SHIGURE.Transport.Exact.Row.Match.Choices,
  SHIGURE.Transport.Exact.Row.Match.extend,
  SHIGURE.Transport.Exact.Row.Match.extend_at,
  SHIGURE.Transport.Exact.Row.Match.varying,
  SHIGURE.Transport.Exact.Row.Match.comparison,
  SHIGURE.Transport.Exact.Row.Match.equivalence,
  SHIGURE.Transport.Exact.CopyingTest.sortSheaf,
  SHIGURE.Transport.Exact.CopyingTest.output,
  SHIGURE.Transport.Exact.CopyingTest.atTest,
  SHIGURE.Transport.Exact.CopyingTest.globalMatch,
  SHIGURE.Transport.Exact.CopyingTest.globalTransport,
  SHIGURE.Transport.Exact.Integer.selectPoint,
  SHIGURE.Transport.Exact.Integer.paired,
  SHIGURE.Transport.Exact.Integer.partialZero,
  SHIGURE.Transport.Exact.Integer.distinguish,
  SHIGURE.Transport.Exact.Integer.both,
  SHIGURE.Transport.Exact.Integer.first,
  SHIGURE.Transport.Exact.Integer.repeated,
  SHIGURE.Transport.Exact.Integer.agreement,
  SHIGURE.Transport.Exact.Integer.twin,
  SHIGURE.Transport.Exact.Integer.hidden,
  SHIGURE.Transport.Exact.Integer.hidden_test,
  SHIGURE.Transport.Exact.ValueFamily,
  SHIGURE.Transport.Exact.ValueFamily.Hom,
  SHIGURE.Transport.Exact.ValueFamily.Hom.ext,
  SHIGURE.Transport.Exact.ValueFamily.identity,
  SHIGURE.Transport.Exact.ValueFamily.comp,
  SHIGURE.Transport.Exact.ValueFamily.evaluate,
  SHIGURE.Transport.Exact.ValueFamily.coefficients,
  SHIGURE.Transport.Exact.ValueFamily.underlying,
  SHIGURE.Transport.Exact.Framed,
  SHIGURE.Transport.Exact.Framed.Hom,
  SHIGURE.Transport.Exact.Framed.Hom.ext,
  SHIGURE.Transport.Exact.Framed.forget,
  SHIGURE.Transport.Exact.Framed.projection,
  SHIGURE.Transport.Exact.Framed.reframe,
  SHIGURE.Transport.Exact.Framed.standard,
  SHIGURE.Transport.Exact.Framed.lift,
  SHIGURE.Transport.Exact.Framed.bijective,
  SHIGURE.Transport.Exact.Row.Match,
  SHIGURE.Transport.Exact.Row.Match.read,
  SHIGURE.Transport.Exact.Row.Match.actual,
  SHIGURE.Transport.Exact.Row.Match.global_square,
  SHIGURE.Transport.Exact.Row.Match.test_square,
  SHIGURE.Transport.Exact.Row.Match.observe,
  SHIGURE.Transport.Exact.Row.Match.observe_map,
  SHIGURE.Transport.Exact.Row.Match.atom_map,
  SHIGURE.Transport.Exact.PolynomialTest.points,
  SHIGURE.Transport.Exact.PolynomialTest.globalOutput,
  SHIGURE.Transport.Exact.PolynomialTest.globalMatch,
  SHIGURE.Transport.Exact.PolynomialTest.globalTransport,
  SHIGURE.Transport.Exact.Row.Output,
  SHIGURE.Transport.Exact.Row.Output.same,
  SHIGURE.Transport.Exact.Row.Output.pull,
  SHIGURE.Transport.Exact.Row.Output.action,
  SHIGURE.Transport.Exact.Row.Output.move_heq,
  SHIGURE.Transport.Exact.Row.Output.total,
  SHIGURE.Transport.Exact.Tested,
  SHIGURE.Transport.Exact.Tested.Hom,
  SHIGURE.Transport.Exact.Tested.Hom.ext,
  SHIGURE.Transport.Exact.Tested.atTest,
  SHIGURE.Transport.Exact.Tested.carriers,
  SHIGURE.Transport.Exact.Tested.probe,
  SHIGURE.Transport.Exact.Row.Match.projection,
  SHIGURE.Transport.Exact.Row.Match.standard,
  SHIGURE.Transport.Exact.Row.Match.chosen,
  SHIGURE.Transport.Exact.Row.Match.transport,
  SHIGURE.Transport.Exact.Row.Match.bijective
]

end SHIGURE.AxiomAudit.Part5GlobalValues

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5GlobalValues
