import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ContextAligned
import Formal.SHIGURE.Part5.Transport.ContextChange
import Formal.SHIGURE.Part5.Transport.ContextCoherence
import Formal.SHIGURE.Part5.Transport.ContextExample
import Formal.SHIGURE.Part5.Transport.ContextExampleChange
import Formal.SHIGURE.Part5.Transport.ContextExampleFamily
import Formal.SHIGURE.Part5.Transport.ContextFamily
import Formal.SHIGURE.Part5.Transport.ContextFixed
import Formal.SHIGURE.Part5.Transport.ContextModels
import Formal.SHIGURE.Part5.Transport.ContextNatural
import Formal.SHIGURE.Part5.Transport.ContextPaste
import Formal.SHIGURE.Part5.Transport.ContextReading
import Formal.SHIGURE.Part5.Transport.ContextRecords
import Formal.SHIGURE.Part5.Transport.ContextRoute
import Formal.SHIGURE.Part5.Transport.ContextRuleFamily
import Formal.SHIGURE.Part5.Transport.ContextRun
import Formal.SHIGURE.Part5.Transport.ContextRunTest
import Formal.SHIGURE.Part5.Transport.ContextSquare
import Formal.SHIGURE.Part5.Transport.ContextStage
import Formal.SHIGURE.Part5.Transport.ContextStrict
import Formal.SHIGURE.Part5.Transport.ContextSystem
import Formal.SHIGURE.Part5.Transport.ContextTyped
import Formal.SHIGURE.Part5.Transport.ContextTypedTest
import Formal.SHIGURE.Part5.Transport.ContextUnit
import Formal.SHIGURE.Part5.Transport.ContextValues
import Formal.SHIGURE.Part5.Transport.ContextValuesTest
import Formal.SHIGURE.Part5.Transport.ContextAlong
import Formal.SHIGURE.Part5.Transport.ContextColor
import Formal.SHIGURE.Part5.Transport.ContextColorChange
import Formal.SHIGURE.Part5.Transport.ContextColorFamily
import Formal.SHIGURE.Part5.Transport.ContextColorGrid
import Formal.SHIGURE.Part5.Transport.ContextGrid
import Formal.SHIGURE.Part5.Transport.ContextGridCandidate
import Formal.SHIGURE.Part5.Transport.ContextGridCandidateTest
import Formal.SHIGURE.Part5.Transport.ContextGridWitness
import Formal.SHIGURE.Part5.Transport.ContextGridWitnessTest
import Formal.SHIGURE.Part5.Transport.ContextLifts

/-! # 第14章 §14.5　解族の宣言制限と係数変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5SolutionContext

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Solution.Change.valid_at,
  SHIGURE.Transport.Solution.Change.alignedComparison,
  SHIGURE.Transport.Solution.Change,
  SHIGURE.Transport.Solution.Change.across,
  SHIGURE.Transport.Solution.Change.square,
  SHIGURE.Transport.Solution.Change.comparison,
  SHIGURE.Transport.Solution.Varying.bits,
  SHIGURE.Transport.Solution.Varying.models,
  SHIGURE.Transport.Solution.Varying.arrow,
  SHIGURE.Transport.Solution.Varying.meaning,
  SHIGURE.Transport.Solution.Varying.point_ext,
  SHIGURE.Transport.Solution.Varying.fixed,
  SHIGURE.Transport.Solution.Varying.system,
  SHIGURE.Transport.Solution.Varying.read,
  SHIGURE.Transport.Solution.Varying.preserves,
  SHIGURE.Transport.Solution.Varying.same,
  SHIGURE.Transport.Solution.Varying.action,
  SHIGURE.Transport.Solution.Varying.switch,
  SHIGURE.Transport.Solution.Varying.test,
  SHIGURE.Transport.Solution.Varying.tree,
  SHIGURE.Transport.Solution.Varying.aligned,
  SHIGURE.Transport.Solution.Varying.comparison,
  SHIGURE.Transport.Solution.System.valid,
  SHIGURE.Transport.Solution.System.evaluate,
  SHIGURE.Transport.Solution.System.family,
  SHIGURE.Transport.Solution.System.action,
  SHIGURE.Transport.Solution.System.move_iso,
  SHIGURE.Transport.Solution.System.move_map,
  SHIGURE.Transport.Solution.Route.square_fixed,
  SHIGURE.Transport.Solution.Reading.models,
  SHIGURE.Transport.Solution.Reading.models_app,
  SHIGURE.Transport.Solution.Change.applyAt,
  SHIGURE.Transport.Solution.Change.natural,
  SHIGURE.Transport.Solution.Change.natural_fst,
  SHIGURE.Transport.Solution.Typed.identity,
  SHIGURE.Transport.Solution.Typed.chain,
  SHIGURE.Transport.Solution.Typed.unit,
  SHIGURE.Transport.Solution.Typed.paste,
  SHIGURE.Transport.Solution.Typed.chain_witness,
  SHIGURE.Transport.Solution.Reading.atEnd,
  SHIGURE.Transport.Solution.Reading.route,
  SHIGURE.Transport.Solution.Reading.route_valid,
  SHIGURE.Transport.Solution.Reading.route_run,
  SHIGURE.Transport.Solution.Reading.restrictIso,
  SHIGURE.Transport.Solution.Reading.familyComparison,
  SHIGURE.Transport.Solution.Route,
  SHIGURE.Transport.Solution.Route.unit,
  SHIGURE.Transport.Solution.Route.thenDo,
  SHIGURE.Transport.Solution.Route.mark,
  SHIGURE.Transport.Solution.Route.unit_mark,
  SHIGURE.Transport.Solution.Route.thenDo_mark,
  SHIGURE.Transport.Solution.Route.Comparison,
  SHIGURE.Transport.Solution.Route.Commutes,
  SHIGURE.Transport.Solution.Reading.inputs,
  SHIGURE.Transport.Solution.Reading.indexed,
  SHIGURE.Transport.Solution.Reading.indexed_record,
  SHIGURE.Transport.Solution.Reading.indexed_naturality,
  SHIGURE.Transport.Solution.Route.marked,
  SHIGURE.Transport.Solution.Route.Valid,
  SHIGURE.Transport.Solution.Route.run,
  SHIGURE.Transport.Solution.Route.run_forget,
  SHIGURE.Transport.Solution.Route.run_iso,
  SHIGURE.Transport.Solution.Route.run_comp_iso,
  SHIGURE.Transport.Solution.Route.run_value,
  SHIGURE.Transport.Solution.Sample.visible,
  SHIGURE.Transport.Solution.Sample.invisible,
  SHIGURE.Transport.Solution.Sample.relabel,
  SHIGURE.Transport.Solution.Sample.hide,
  SHIGURE.Transport.Solution.Sample.good,
  SHIGURE.Transport.Solution.Sample.bad,
  SHIGURE.Transport.Solution.Sample.hide_valid,
  SHIGURE.Transport.Solution.Sample.compareWithUnit,
  SHIGURE.Transport.Solution.Sample.output_test,
  SHIGURE.Transport.Solution.Sample.unitThenHide,
  SHIGURE.Transport.Solution.Route.Commutes.mark,
  SHIGURE.Transport.Solution.Route.squareIso,
  SHIGURE.Transport.Solution.Route.squareIso_fst,
  SHIGURE.Transport.Solution.Route.square_value,
  SHIGURE.Transport.Solution.Stage,
  SHIGURE.Transport.Solution.Stage.Sol,
  SHIGURE.Transport.Solution.Stage.forget,
  SHIGURE.Transport.Solution.Stage.hom_ext,
  SHIGURE.Transport.Solution.Stage.lift,
  SHIGURE.Transport.Solution.Stage.lift_fst,
  SHIGURE.Transport.Solution.Stage.liftIso,
  SHIGURE.Transport.Solution.Stage.liftIso_fst,
  SHIGURE.Transport.Solution.Reading.strictSquare,
  SHIGURE.Transport.Solution.Reading.strict_witness,
  SHIGURE.Transport.Solution.System,
  SHIGURE.Transport.Solution.System.recordGroupoid,
  SHIGURE.Transport.Solution.System.ends,
  SHIGURE.Transport.Solution.System.point,
  SHIGURE.Transport.Solution.System.Marked,
  SHIGURE.Transport.Solution.System.Tests,
  SHIGURE.Transport.Solution.System.stage,
  SHIGURE.Transport.Solution.System.move,
  SHIGURE.Transport.Solution.Typed,
  SHIGURE.Transport.Solution.Typed.witnesses,
  SHIGURE.Transport.Solution.Typed.expression,
  SHIGURE.Transport.Solution.Typed.candidate,
  SHIGURE.Transport.Solution.Typed.candidate_value,
  SHIGURE.Transport.Solution.BitRules.twice,
  SHIGURE.Transport.Solution.BitRules.once,
  SHIGURE.Transport.Solution.BitRules.twice_witness,
  SHIGURE.Transport.Solution.Route.unitIso,
  SHIGURE.Transport.Solution.Route.unitIso_fst,
  SHIGURE.Transport.Solution.Route.compIso,
  SHIGURE.Transport.Solution.Route.compIso_fst,
  SHIGURE.Transport.Solution.Formula.Natural,
  SHIGURE.Transport.Solution.Formula.Values,
  SHIGURE.Transport.Solution.Formula.Aligned,
  SHIGURE.Transport.Solution.Formula.Values.Coherent,
  SHIGURE.Transport.Solution.Formula.Values.coherent_node,
  SHIGURE.Transport.Solution.Formula.Aligned.coherent,
  SHIGURE.Transport.Solution.Formula.Aligned.output,
  SHIGURE.Transport.Solution.Formula.Aligned.at_base,
  SHIGURE.Transport.Solution.Formula.Aligned.source,
  SHIGURE.Transport.Solution.Formula.Aligned.target,
  SHIGURE.Transport.Solution.Formula.Example.bits,
  SHIGURE.Transport.Solution.Formula.Example.units,
  SHIGURE.Transport.Solution.Formula.Example.discard,
  SHIGURE.Transport.Solution.Formula.Example.chosen,
  SHIGURE.Transport.Solution.Formula.Example.toggle,
  SHIGURE.Transport.Solution.Formula.Example.fails,
  SHIGURE.Transport.Solution.Formula.Example.incoherent,
  SHIGURE.Transport.Solution.Formula.Example.works,
  SHIGURE.Transport.Solution.Formula.Example.rejects,
  SHIGURE.Transport.Solution.Along,
  SHIGURE.Transport.Solution.Exchange,
  SHIGURE.Transport.Solution.Vertical,
  SHIGURE.Transport.Solution.Vertical.records,
  SHIGURE.Transport.Solution.Grid,
  SHIGURE.Transport.Solution.TwoColors.Color,
  SHIGURE.Transport.Solution.TwoColors.Entry,
  SHIGURE.Transport.Solution.TwoColors.shape,
  SHIGURE.Transport.Solution.TwoColors.data,
  SHIGURE.Transport.Solution.TwoColors.typeGroup,
  SHIGURE.Transport.Solution.TwoColors.paramGroup,
  SHIGURE.Transport.Solution.TwoColors.color_ext,
  SHIGURE.Transport.Solution.TwoColors.thin,
  SHIGURE.Transport.Solution.TwoColors.rule,
  SHIGURE.Transport.Solution.TwoColors.tint,
  SHIGURE.Transport.Solution.TwoColors.paint,
  SHIGURE.Transport.Solution.TwoColors.shift,
  SHIGURE.Transport.Solution.TwoColors.lift,
  SHIGURE.Transport.Solution.TwoColors.edges,
  SHIGURE.Transport.Solution.TwoColors.stroke,
  SHIGURE.Transport.Solution.TwoColors.unique,
  SHIGURE.Transport.Solution.TwoColors.meaning,
  SHIGURE.Transport.Solution.TwoColors.system,
  SHIGURE.Transport.Solution.TwoColors.action,
  SHIGURE.Transport.Solution.TwoColors.retained,
  SHIGURE.Transport.Solution.TwoColors.read,
  SHIGURE.Transport.Solution.TwoColors.aligned,
  SHIGURE.Transport.Solution.TwoColors.comparison,
  SHIGURE.Transport.Solution.TwoColors.paramThin,
  SHIGURE.Transport.Solution.TwoColors.vertical,
  SHIGURE.Transport.Solution.TwoColors.colors,
  SHIGURE.Transport.Solution.TwoColors.grid,
  SHIGURE.Transport.Solution.TwoColors.blank,
  SHIGURE.Transport.Solution.TwoColors.obstruction,
  SHIGURE.Transport.Solution.Grid.change,
  SHIGURE.Transport.Solution.Grid.change_output,
  SHIGURE.Transport.Solution.RuleNode,
  SHIGURE.Transport.Solution.RuleNode.parameter,
  SHIGURE.Transport.Solution.RuleNode.map,
  SHIGURE.Transport.Solution.RuleNode.parameter_map,
  SHIGURE.Transport.Solution.Exchange.evaluated,
  SHIGURE.Transport.Solution.Exchange.evaluated_hom,
  SHIGURE.Transport.Solution.Exchange.evaluated_one,
  SHIGURE.Transport.Solution.Exchange.evaluated_two,
  SHIGURE.Transport.Solution.Grid.parameter,
  SHIGURE.Transport.Solution.Grid.candidate,
  SHIGURE.Transport.Solution.TwoColors.nullary,
  SHIGURE.Transport.Solution.TwoColors.nullary_eval,
  SHIGURE.Transport.Solution.TwoColors.nullary_parameter,
  SHIGURE.Transport.Solution.TwoColors.eval_paint,
  SHIGURE.Transport.Solution.TwoColors.nullary_comparison,
  SHIGURE.Transport.Solution.Witness.Leaf,
  SHIGURE.Transport.Solution.Witness.Leaf.get,
  SHIGURE.Transport.Solution.Witness.Leaf.value_ext,
  SHIGURE.Transport.Solution.Witness.Leaf.get_map,
  SHIGURE.Transport.Solution.Witness.Leaf.path,
  SHIGURE.Transport.Solution.Grid.witnessIso,
  SHIGURE.Transport.Solution.Grid.witnessArrow,
  SHIGURE.Transport.Solution.Grid.witnessArrow_eq,
  SHIGURE.Transport.Solution.Grid.witness_unit,
  SHIGURE.Transport.Solution.Grid.step_leaf,
  SHIGURE.Transport.Solution.Grid.witness_comp,
  SHIGURE.Transport.Solution.TwoColors.witness_components,
  SHIGURE.Transport.Solution.LiftMap,
  SHIGURE.Transport.Solution.LiftMap.act,
  SHIGURE.Transport.Solution.LiftMap.records,
  SHIGURE.Transport.Solution.LiftReading,
  SHIGURE.Transport.Solution.LiftReading.read
]

end SHIGURE.AxiomAudit.Part5SolutionContext

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5SolutionContext
