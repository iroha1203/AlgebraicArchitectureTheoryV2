import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.RecordCoherence
import Formal.SHIGURE.Part5.Transport.RecordComparison
import Formal.SHIGURE.Part5.Transport.RecordCondition
import Formal.SHIGURE.Part5.Transport.RecordDescent
import Formal.SHIGURE.Part5.Transport.RecordDiagram
import Formal.SHIGURE.Part5.Transport.RecordExample
import Formal.SHIGURE.Part5.Transport.RecordFixed
import Formal.SHIGURE.Part5.Transport.RecordFunctions
import Formal.SHIGURE.Part5.Transport.RecordGraph
import Formal.SHIGURE.Part5.Transport.RecordKeepTest
import Formal.SHIGURE.Part5.Transport.RecordLift
import Formal.SHIGURE.Part5.Transport.RecordObservation
import Formal.SHIGURE.Part5.Transport.RecordProjections
import Formal.SHIGURE.Part5.Transport.RecordRelation
import Formal.SHIGURE.Part5.Transport.RecordScalars
import Formal.SHIGURE.Part5.Transport.RecordSquare
import Formal.SHIGURE.Part5.Transport.RecordTensor
import Formal.SHIGURE.Part5.Transport.RecordWitness

/-! # 第14章 §14.2–14.3　記録と標準比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Records

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Exact.FiberLift.identityComparison,
  SHIGURE.Transport.Exact.FiberLift.identityComparison_val,
  SHIGURE.Transport.Exact.FiberLift.identityComparison_comm,
  SHIGURE.Transport.Exact.FiberLift.identityComparison_unique,
  SHIGURE.Transport.Exact.FiberLift.comparisonOfEq,
  SHIGURE.Transport.Exact.FiberLift.comparisonOfEq_val,
  SHIGURE.Transport.Exact.FiberLift.comparison_assoc,
  SHIGURE.Transport.Exact.FiberLift.comparison_id_comp,
  SHIGURE.Transport.Exact.FiberLift.comparison_comp_id,
  SHIGURE.Transport.Exact.FiberLift.trivial,
  SHIGURE.Transport.Exact.FiberLift.together,
  SHIGURE.Transport.Exact.FiberLift.sequential,
  SHIGURE.Transport.Exact.FiberLift.comparison,
  SHIGURE.Transport.Exact.FiberLift.comparison_val,
  SHIGURE.Transport.Exact.FiberLift.comparison_comm,
  SHIGURE.Transport.Exact.FiberLift.comparison_unique,
  SHIGURE.Transport.Exact.Record.checked,
  SHIGURE.Transport.Exact.Record.checked_tower,
  SHIGURE.Transport.Exact.Record.descent_exchange,
  SHIGURE.Transport.Exact.Record.recover_comparison,
  SHIGURE.Transport.Exact.Diagram,
  SHIGURE.Transport.Exact.Diagram.raw,
  SHIGURE.Transport.Exact.Diagram.Hom,
  SHIGURE.Transport.Exact.Diagram.Hom.ext,
  SHIGURE.Transport.Exact.Diagram.identity,
  SHIGURE.Transport.Exact.Diagram.comp,
  SHIGURE.Transport.Exact.Diagram.projection,
  SHIGURE.Transport.Exact.Diagram.forget,
  SHIGURE.Transport.Exact.Diagram.vertex,
  SHIGURE.Transport.Exact.Diagram.move,
  SHIGURE.Transport.Exact.Diagram.standard,
  SHIGURE.Transport.Exact.Diagram.bijective,
  SHIGURE.Transport.Exact.Integer.number,
  SHIGURE.Transport.Exact.Integer.numbers,
  SHIGURE.Transport.Exact.Integer.source,
  SHIGURE.Transport.Exact.Integer.destination,
  SHIGURE.Transport.Exact.Integer.zeroRecord,
  SHIGURE.Transport.Exact.Integer.witness_test,
  SHIGURE.Transport.Exact.Integer.record_factor,
  SHIGURE.Transport.Exact.Integer.twice_sign,
  SHIGURE.Transport.Exact.Diagram.restrict,
  SHIGURE.Transport.Exact.Diagram.restrict_standard,
  SHIGURE.Transport.Exact.Diagram.identify,
  SHIGURE.Transport.Exact.Diagram.standard_identify,
  SHIGURE.Transport.Exact.Record.subdiagram,
  SHIGURE.Transport.Exact.Record.subdiagram_standard,
  SHIGURE.Transport.Exact.Record.subdiagram_factor,
  SHIGURE.Transport.Exact.Record.factor_fixed,
  SHIGURE.Transport.Exact.Record.Keep,
  SHIGURE.Transport.Exact.Record.restrict,
  SHIGURE.Transport.Exact.Record.restrictMove,
  SHIGURE.Transport.Exact.Record.restrictMove_val,
  SHIGURE.Transport.Exact.Record.restrict_standard,
  SHIGURE.Transport.Exact.Record.restrict_factor,
  SHIGURE.Transport.Exact.Witnesses.functions,
  SHIGURE.Transport.Exact.Witnesses.functions_apply,
  SHIGURE.Transport.Exact.Integer.graphValues,
  SHIGURE.Transport.Exact.Integer.graphs,
  SHIGURE.Transport.Exact.Integer.graphSource,
  SHIGURE.Transport.Exact.Integer.graphTarget,
  SHIGURE.Transport.Exact.Integer.graphZero,
  SHIGURE.Transport.Exact.Integer.wrong_graph,
  SHIGURE.Transport.Exact.Integer.transported_graph,
  SHIGURE.Transport.Exact.Integer.keepFunction,
  SHIGURE.Transport.Exact.Integer.no_constant,
  SHIGURE.Transport.Exact.Record.lift,
  SHIGURE.Transport.Exact.Record.atBase,
  SHIGURE.Transport.Exact.Record.comparison_val,
  SHIGURE.Transport.Exact.Record.identity_val,
  SHIGURE.Transport.Exact.Record.vertex_comparison,
  SHIGURE.Transport.Exact.Record.vertex_identity,
  SHIGURE.Transport.Exact.Record.readComparison,
  SHIGURE.Transport.Exact.Record.quantity_comparison,
  SHIGURE.Transport.Exact.Record.fact_comparison,
  SHIGURE.Transport.Exact.Record.observe,
  SHIGURE.Transport.Exact.Record.change,
  SHIGURE.Transport.Exact.Record.observe_comparison,
  SHIGURE.Transport.Exact.Record.observe_identity,
  SHIGURE.Transport.Exact.Record.change_comparison,
  SHIGURE.Transport.Exact.Record.change_identity,
  SHIGURE.Transport.Exact.Witnesses,
  SHIGURE.Transport.Exact.Witnesses.Elements,
  SHIGURE.Transport.Exact.Witnesses.forget,
  SHIGURE.Transport.Exact.Witnesses.points,
  SHIGURE.Transport.Exact.Record.retained_product,
  SHIGURE.Transport.Exact.Record.retained_map,
  SHIGURE.Transport.Exact.Record.retained_exchange,
  SHIGURE.Transport.Exact.Record.retained_natural,
  SHIGURE.Transport.Exact.Integer.elements,
  SHIGURE.Transport.Exact.Integer.endomaps,
  SHIGURE.Transport.Exact.Integer.squareSource,
  SHIGURE.Transport.Exact.Integer.functionTarget,
  SHIGURE.Transport.Exact.Integer.multiple,
  SHIGURE.Transport.Exact.Integer.rejects_constant,
  SHIGURE.Transport.Exact.Integer.factor_marked,
  SHIGURE.Transport.Exact.TensorTest.linearPart,
  SHIGURE.Transport.Exact.TensorTest.compare_scalars,
  SHIGURE.Transport.Exact.Record.projection,
  SHIGURE.Transport.Exact.Record.move,
  SHIGURE.Transport.Exact.Record.standard,
  SHIGURE.Transport.Exact.Record.forget_standard,
  SHIGURE.Transport.Exact.Record.tower,
  SHIGURE.Transport.Exact.Record.bijective,
  SHIGURE.Transport.Exact.Record.factor
]

end SHIGURE.AxiomAudit.Part5Records

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Records
