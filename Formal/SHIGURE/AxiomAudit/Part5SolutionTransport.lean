import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.SolutionAdmissible
import Formal.SHIGURE.Part5.Transport.SolutionComparisonTest
import Formal.SHIGURE.Part5.Transport.SolutionEndpoint
import Formal.SHIGURE.Part5.Transport.SolutionEvaluationEquivalence
import Formal.SHIGURE.Part5.Transport.SolutionFiber
import Formal.SHIGURE.Part5.Transport.SolutionFiberEquivalence
import Formal.SHIGURE.Part5.Transport.SolutionFiberTest
import Formal.SHIGURE.Part5.Transport.SolutionFixed
import Formal.SHIGURE.Part5.Transport.SolutionFixedReading
import Formal.SHIGURE.Part5.Transport.SolutionFixedTest
import Formal.SHIGURE.Part5.Transport.SolutionFormula
import Formal.SHIGURE.Part5.Transport.SolutionFormulaTest
import Formal.SHIGURE.Part5.Transport.SolutionReading
import Formal.SHIGURE.Part5.Transport.SolutionReadingTest
import Formal.SHIGURE.Part5.Transport.SolutionRuleTest
import Formal.SHIGURE.Part5.Transport.SolutionRules

/-! # 第14章 §14.5　条件付き解族の輸送の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5SolutionTransport

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Solution.Reading.raw,
  SHIGURE.Transport.Solution.Reading.candidate,
  SHIGURE.Transport.Solution.Reading.onSyntax,
  SHIGURE.Transport.Solution.Reading.comparison_word,
  SHIGURE.Transport.Solution.Reading.admitted,
  SHIGURE.Transport.Solution.Reading.admitted_obj,
  SHIGURE.Transport.Solution.Reading.admitted_map,
  SHIGURE.Transport.Solution.Reading.admitted_equivalence,
  SHIGURE.Transport.Solution.BitRules.joined,
  SHIGURE.Transport.Solution.BitRules.joinedGroupoid,
  SHIGURE.Transport.Solution.BitRules.atBit,
  SHIGURE.Transport.Solution.BitRules.jump,
  SHIGURE.Transport.Solution.BitRules.invariant_test,
  SHIGURE.Transport.Solution.BitRules.toDiscrete,
  SHIGURE.Transport.Solution.BitRules.joinedCollapse,
  SHIGURE.Transport.Solution.BitRules.no_comparisons,
  SHIGURE.Transport.Solution.Reading.endpoint,
  SHIGURE.Transport.Solution.Reading.square,
  SHIGURE.Transport.Solution.Reading.marked,
  SHIGURE.Transport.Solution.Reading.marked_iso,
  SHIGURE.Transport.Solution.Reading.marked_obj,
  SHIGURE.Transport.Solution.evaluation_equivalence,
  SHIGURE.Transport.Solution.Fiber,
  SHIGURE.Transport.Solution.transport,
  SHIGURE.Transport.Solution.transport_fixed,
  SHIGURE.Transport.Solution.transport_value,
  SHIGURE.Transport.Solution.transport_map,
  SHIGURE.Transport.Solution.transport_iso,
  SHIGURE.Transport.Solution.transport_equivalence,
  SHIGURE.Transport.Solution.Sample.point,
  SHIGURE.Transport.Solution.Sample.projection,
  SHIGURE.Transport.Solution.Sample.bit,
  SHIGURE.Transport.Solution.Sample.star,
  SHIGURE.Transport.Solution.Sample.collapse,
  SHIGURE.Transport.Solution.Sample.solution,
  SHIGURE.Transport.Solution.Sample.forget,
  SHIGURE.Transport.Solution.Sample.distinct,
  SHIGURE.Transport.Solution.Sample.fails_reflection,
  SHIGURE.Transport.Solution.Sample.forget_equivalence,
  SHIGURE.Transport.Solution.Sample.narrow,
  SHIGURE.Transport.Solution.Sample.narrow_not_essSurj,
  SHIGURE.Transport.Solution.fixedIdentification,
  SHIGURE.Transport.Solution.fixedIdentification_hom_app,
  SHIGURE.Transport.Solution.fixedIdentification_naturality,
  SHIGURE.Transport.Solution.fixedIdentification_diagram,
  SHIGURE.Transport.Solution.fixedDiagramMap,
  SHIGURE.Transport.Solution.fixedDiagramMap_record,
  SHIGURE.Transport.Solution.fixedDiagramMap_iso,
  SHIGURE.Transport.Solution.fixedDiagramMap_hom_app,
  SHIGURE.Transport.Solution.fixedDiagramMap_map,
  SHIGURE.Transport.Solution.fixedDiagramMap_naturality,
  SHIGURE.Transport.Solution.fixedDiagramMap_identification,
  SHIGURE.Transport.Solution.Reading.solutions_fixed,
  SHIGURE.Transport.Solution.Reading.solutions_fixed_map,
  SHIGURE.Transport.Solution.Identification.diagram,
  SHIGURE.Transport.Solution.Identification.extract,
  SHIGURE.Transport.Solution.Identification.flip,
  SHIGURE.Transport.Solution.Identification.mark,
  SHIGURE.Transport.Solution.Identification.origin,
  SHIGURE.Transport.Solution.Identification.detects,
  SHIGURE.Transport.Solution.Identification.retained,
  SHIGURE.Transport.Solution.Formula,
  SHIGURE.Transport.Solution.Formula.eval,
  SHIGURE.Transport.Solution.Formula.eval_leaf,
  SHIGURE.Transport.Solution.Formula.eval_node,
  SHIGURE.Transport.Solution.Formula.invariant,
  SHIGURE.Transport.Solution.Formula.evaluation,
  SHIGURE.Transport.Solution.Formula.evaluation_obj,
  SHIGURE.Transport.Solution.Formula.Respects,
  SHIGURE.Transport.Solution.Formula.Respects.eval_map,
  SHIGURE.Transport.Solution.Formula.comparison,
  SHIGURE.Transport.Solution.Binary.unary,
  SHIGURE.Transport.Solution.Binary.collapse,
  SHIGURE.Transport.Solution.Binary.accepts,
  SHIGURE.Transport.Solution.Binary.rejects,
  SHIGURE.Transport.Solution.Reading.evaluate,
  SHIGURE.Transport.Solution.Reading.solutions,
  SHIGURE.Transport.Solution.Reading.solutions_obj,
  SHIGURE.Transport.Solution.Reading.solutions_witness,
  SHIGURE.Transport.Solution.Reading.solutions_map,
  SHIGURE.Transport.Solution.Reading.solutions_equivalence,
  SHIGURE.Transport.Solution.BitRules.arrow,
  SHIGURE.Transport.Solution.BitRules.compare,
  SHIGURE.Transport.Solution.BitRules.raw_equivalence,
  SHIGURE.Transport.Solution.BitRules.point,
  SHIGURE.Transport.Solution.BitRules.bit,
  SHIGURE.Transport.Solution.BitRules.hidden,
  SHIGURE.Transport.Solution.BitRules.leaf,
  SHIGURE.Transport.Solution.BitRules.equivalent,
  SHIGURE.Transport.Solution.BitRules.collapse_not_full,
  SHIGURE.Transport.Solution.BitRules.shape,
  SHIGURE.Transport.Solution.BitRules.data,
  SHIGURE.Transport.Solution.BitRules.bitGroupoid,
  SHIGURE.Transport.Solution.BitRules.bitThin,
  SHIGURE.Transport.Solution.BitRules.rules,
  SHIGURE.Transport.Solution.BitRules.onBits,
  SHIGURE.Transport.Solution.BitRules.comparisons,
  SHIGURE.Transport.Solution.BitRules.edges,
  SHIGURE.Transport.Solution.BitRules.reading,
  SHIGURE.Transport.Solution.BitRules.changed_witness,
  SHIGURE.Transport.Solution.Witness,
  SHIGURE.Transport.Solution.Witness.Value,
  SHIGURE.Transport.Solution.Witness.map,
  SHIGURE.Transport.Solution.Witness.map_pair,
  SHIGURE.Transport.Solution.Comparisons,
  SHIGURE.Transport.Solution.Comparisons.raw,
  SHIGURE.Transport.Solution.Comparisons.inverse,
  SHIGURE.Transport.Solution.Rules,
  SHIGURE.Transport.Solution.Reading
]

end SHIGURE.AxiomAudit.Part5SolutionTransport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5SolutionTransport
