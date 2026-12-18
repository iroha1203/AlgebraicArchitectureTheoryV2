import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ModeCarrier
import Formal.SHIGURE.Part5.Transport.ModeComposition
import Formal.SHIGURE.Part5.Transport.ModeCoordinates
import Formal.SHIGURE.Part5.Transport.ModeCopying
import Formal.SHIGURE.Part5.Transport.ModeCopyingRow
import Formal.SHIGURE.Part5.Transport.ModeEvaluation
import Formal.SHIGURE.Part5.Transport.ModeFixed
import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates
import Formal.SHIGURE.Part5.Transport.ModeFixedCopying
import Formal.SHIGURE.Part5.Transport.ModeFixedPolynomial
import Formal.SHIGURE.Part5.Transport.ModeFixedTest
import Formal.SHIGURE.Part5.Transport.ModeInteger
import Formal.SHIGURE.Part5.Transport.ModeIntegerTest
import Formal.SHIGURE.Part5.Transport.ModeIntegerValue
import Formal.SHIGURE.Part5.Transport.ModeLift
import Formal.SHIGURE.Part5.Transport.ModeObservation
import Formal.SHIGURE.Part5.Transport.ModePolynomial
import Formal.SHIGURE.Part5.Transport.ModePolynomialRow
import Formal.SHIGURE.Part5.Transport.ModeProbe
import Formal.SHIGURE.Part5.Transport.ModeReading
import Formal.SHIGURE.Part5.Transport.ModeRow
import Formal.SHIGURE.Part5.Transport.ModeSquare
import Formal.SHIGURE.Part5.Transport.ModeTheory
import Formal.SHIGURE.Part5.Transport.ModeTransport

/-! # 第14章 §14.2　複製・多項式の輸送の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ModeTransport

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Exact.Row.Carrier,
  SHIGURE.Transport.Exact.Row.Carrier.same,
  SHIGURE.Transport.Exact.Row.Carrier.action,
  SHIGURE.Transport.Exact.Row.Carrier.pull,
  SHIGURE.Transport.Exact.Row.Carrier.total,
  SHIGURE.Transport.Exact.Row.Carrier.cartesian,
  SHIGURE.Transport.Exact.Row.unit,
  SHIGURE.Transport.Exact.Row.pull,
  SHIGURE.Transport.Exact.Row.comp,
  SHIGURE.Transport.Exact.Row.evaluation,
  SHIGURE.Transport.Exact.Row.vertical_apply,
  SHIGURE.Transport.Exact.Row.Coordinates,
  SHIGURE.Transport.Exact.Row.unchanged,
  SHIGURE.Transport.Exact.Row.vertical_fixed,
  SHIGURE.Transport.Exact.Row.coordinates,
  SHIGURE.Transport.Exact.Row.chosen,
  SHIGURE.Transport.Exact.CopyingTest.square,
  SHIGURE.Transport.Exact.CopyingTest.models,
  SHIGURE.Transport.Exact.CopyingTest.row,
  SHIGURE.Transport.Exact.CopyingTest.transport,
  SHIGURE.Transport.Exact.CopyingTest.laws,
  SHIGURE.Transport.Exact.Evaluation,
  SHIGURE.Transport.Exact.Evaluation.functor,
  SHIGURE.Transport.Exact.Evaluation.display,
  SHIGURE.Transport.Exact.Evaluation.projection,
  SHIGURE.Transport.Exact.Evaluation.scalar,
  SHIGURE.Transport.Exact.Row.coefficient,
  SHIGURE.Transport.Exact.Row.Fixed,
  SHIGURE.Transport.Exact.Row.fixedProjection,
  SHIGURE.Transport.Exact.Row.identity_on_carrier,
  SHIGURE.Transport.Exact.Row.fixedFamily,
  SHIGURE.Transport.Exact.Row.canonical_fixed,
  SHIGURE.Transport.Exact.Row.fixedStandard,
  SHIGURE.Transport.Exact.Row.fixedTransport,
  SHIGURE.Transport.Exact.Row.FixedCoordinates,
  SHIGURE.Transport.Exact.Row.vertical_identity,
  SHIGURE.Transport.Exact.Row.fixedChosen,
  SHIGURE.Transport.Exact.Row.fixed_bijective,
  SHIGURE.Transport.Exact.CopyingTest.carriers,
  SHIGURE.Transport.Exact.CopyingTest.coefficients,
  SHIGURE.Transport.Exact.CopyingTest.fixedTransport,
  SHIGURE.Transport.Exact.CopyingTest.coordinates,
  SHIGURE.Transport.Exact.PolynomialTest.carriers,
  SHIGURE.Transport.Exact.PolynomialTest.coefficients,
  SHIGURE.Transport.Exact.PolynomialTest.fixedTransport,
  SHIGURE.Transport.Exact.PolynomialTest.coordinates,
  SHIGURE.Transport.Exact.Integer.originalCarrier,
  SHIGURE.Transport.Exact.Integer.atOne,
  SHIGURE.Transport.Exact.Integer.atZero,
  SHIGURE.Transport.Exact.Integer.carrier_test,
  SHIGURE.Transport.Exact.Integer.sign_test,
  SHIGURE.Transport.Exact.Integer.theory,
  SHIGURE.Transport.Exact.Integer.model,
  SHIGURE.Transport.Exact.Integer.written,
  SHIGURE.Transport.Exact.Integer.value,
  SHIGURE.Transport.Exact.Integer.embed,
  SHIGURE.Transport.Exact.Integer.raw,
  SHIGURE.Transport.Exact.Integer.base,
  SHIGURE.Transport.Exact.Integer.act,
  SHIGURE.Transport.Exact.Integer.arrow,
  SHIGURE.Transport.Exact.Integer.Index,
  SHIGURE.Transport.Exact.Integer.bases,
  SHIGURE.Transport.Exact.Integer.models,
  SHIGURE.Transport.Exact.Integer.row,
  SHIGURE.Transport.Exact.Integer.index,
  SHIGURE.Transport.Exact.Integer.sign,
  SHIGURE.Transport.Exact.Integer.zero,
  SHIGURE.Transport.Exact.Integer.not_exact,
  SHIGURE.Transport.Exact.Integer.input,
  SHIGURE.Transport.Exact.Integer.reading,
  SHIGURE.Transport.Exact.Integer.zeroInput,
  SHIGURE.Transport.Exact.Integer.zeroReading,
  SHIGURE.Transport.Exact.Integer.zeroModel,
  SHIGURE.Transport.Exact.Integer.zeroMap,
  SHIGURE.Transport.Exact.Integer.test,
  SHIGURE.Transport.Exact.Integer.factor,
  SHIGURE.Transport.Exact.Integer.one,
  SHIGURE.Transport.Exact.Integer.rejects_zero,
  SHIGURE.Transport.Exact.Integer.original,
  SHIGURE.Transport.Exact.Integer.reversed,
  SHIGURE.Transport.Exact.Evaluation.Change,
  SHIGURE.Transport.Exact.Evaluation.Change.underlying,
  SHIGURE.Transport.Exact.Evaluation.Change.choice,
  SHIGURE.Transport.Exact.Evaluation.Change.target,
  SHIGURE.Transport.Exact.Evaluation.Change.standard,
  SHIGURE.Transport.Exact.Evaluation.Change.strong,
  SHIGURE.Transport.Exact.Evaluation.observe,
  SHIGURE.Transport.Exact.Evaluation.observe_map,
  SHIGURE.Transport.Exact.Evaluation.observation_fact,
  SHIGURE.Transport.Exact.PolynomialTest.pullback_restrict,
  SHIGURE.Transport.Exact.PolynomialTest.read,
  SHIGURE.Transport.Exact.PolynomialTest.read_holds,
  SHIGURE.Transport.Exact.PolynomialTest.read_map_apply,
  SHIGURE.Transport.Exact.PolynomialTest.square,
  SHIGURE.Transport.Exact.PolynomialTest.theories,
  SHIGURE.Transport.Exact.PolynomialTest.models,
  SHIGURE.Transport.Exact.PolynomialTest.row,
  SHIGURE.Transport.Exact.PolynomialTest.transport,
  SHIGURE.Transport.Exact.PolynomialTest.laws,
  SHIGURE.Transport.Exact.Probe.primitives,
  SHIGURE.Transport.Exact.Probe.Labels,
  SHIGURE.Transport.Exact.Probe.ofFact,
  SHIGURE.Transport.Exact.Probe.base,
  SHIGURE.Transport.Exact.Probe.support,
  SHIGURE.Transport.Exact.Probe.arrow,
  SHIGURE.Transport.Exact.Probe.functor,
  SHIGURE.Transport.Exact.Probe.structure_only,
  SHIGURE.Transport.Exact.Reading,
  SHIGURE.Transport.Exact.Reading.Hom,
  SHIGURE.Transport.Exact.Reading.Hom.ext,
  SHIGURE.Transport.Exact.Reading.identity,
  SHIGURE.Transport.Exact.Reading.comp,
  SHIGURE.Transport.Exact.Reading.projection,
  SHIGURE.Transport.Exact.Reading.forget,
  SHIGURE.Transport.Exact.Reading.iso,
  SHIGURE.Transport.Exact.restrict,
  SHIGURE.Transport.Exact.Row,
  SHIGURE.Transport.Exact.Row.TotalModel,
  SHIGURE.Transport.Exact.Row.forget,
  SHIGURE.Transport.Exact.Row.data,
  SHIGURE.Transport.Exact.Row.reduct,
  SHIGURE.Transport.Exact.Row.state,
  SHIGURE.Transport.Exact.Row.eq_apply,
  SHIGURE.Transport.Exact.Row.state_apply,
  SHIGURE.Transport.Exact.restrict_eq,
  SHIGURE.Transport.Exact.restrict_id,
  SHIGURE.Transport.Exact.Vocabulary.theoryMap,
  SHIGURE.Transport.Exact.Vocabulary.theoryMap_id,
  SHIGURE.Transport.Exact.Vocabulary.theoryMap_comp,
  SHIGURE.Transport.Exact.Vocabulary.theory,
  SHIGURE.Transport.Exact.Row.Object,
  SHIGURE.Transport.Exact.Row.projection,
  SHIGURE.Transport.Exact.Row.cartesian_fixed,
  SHIGURE.Transport.Exact.Row.canonical,
  SHIGURE.Transport.Exact.Row.bijective,
  SHIGURE.Transport.Exact.Row.atSource,
  SHIGURE.Transport.Exact.Row.family,
  SHIGURE.Transport.Exact.Row.standard,
  SHIGURE.Transport.Exact.Row.transport
]

end SHIGURE.AxiomAudit.Part5ModeTransport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ModeTransport
