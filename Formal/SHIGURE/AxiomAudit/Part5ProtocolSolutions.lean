import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.MarkedProtocolAlong
import Formal.SHIGURE.Part5.Transport.MarkedProtocolClosure
import Formal.SHIGURE.Part5.Transport.MarkedProtocolComparison
import Formal.SHIGURE.Part5.Transport.MarkedProtocolEdges
import Formal.SHIGURE.Part5.Transport.MarkedProtocolEndpoint
import Formal.SHIGURE.Part5.Transport.MarkedProtocolEvaluation
import Formal.SHIGURE.Part5.Transport.MarkedProtocolFailure
import Formal.SHIGURE.Part5.Transport.MarkedProtocolFixed
import Formal.SHIGURE.Part5.Transport.MarkedProtocolFixedSolutions
import Formal.SHIGURE.Part5.Transport.MarkedProtocolFixedTest
import Formal.SHIGURE.Part5.Transport.MarkedProtocolInvariant
import Formal.SHIGURE.Part5.Transport.MarkedProtocolJoin
import Formal.SHIGURE.Part5.Transport.MarkedProtocolJoinTest
import Formal.SHIGURE.Part5.Transport.MarkedProtocolKeep
import Formal.SHIGURE.Part5.Transport.MarkedProtocolLawTest
import Formal.SHIGURE.Part5.Transport.MarkedProtocolLaws
import Formal.SHIGURE.Part5.Transport.MarkedProtocolMeaning
import Formal.SHIGURE.Part5.Transport.MarkedProtocolNative
import Formal.SHIGURE.Part5.Transport.MarkedProtocolObstruction
import Formal.SHIGURE.Part5.Transport.MarkedProtocolReading
import Formal.SHIGURE.Part5.Transport.MarkedProtocolRestriction
import Formal.SHIGURE.Part5.Transport.MarkedProtocolRules
import Formal.SHIGURE.Part5.Transport.MarkedProtocolSolutions
import Formal.SHIGURE.Part5.Transport.MarkedProtocolState
import Formal.SHIGURE.Part5.Transport.MarkedProtocolStateMap
import Formal.SHIGURE.Part5.Transport.MarkedProtocolStep
import Formal.SHIGURE.Part5.Transport.MarkedProtocolSwap
import Formal.SHIGURE.Part5.Transport.MarkedProtocolTree
import Formal.SHIGURE.Part5.Transport.MarkedProtocolTreeMap
import Formal.SHIGURE.Part5.Transport.MarkedProtocolTwice

/-! # 第14章 §14.5　protocol の制限と印付き解族の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ProtocolSolutions

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Execution.Marked.paths_comp,
  SHIGURE.Transport.Execution.Marked.paths_id,
  SHIGURE.Transport.Execution.Marked.along,
  SHIGURE.Transport.Execution.Marked.alongStep,
  SHIGURE.Transport.Execution.Marked.select_comp,
  SHIGURE.Transport.Execution.Marked.along_id,
  SHIGURE.Transport.Execution.Marked.steps_comp,
  SHIGURE.Transport.Execution.Marked.allowed_unit,
  SHIGURE.Transport.Execution.Marked.arrow_unit,
  SHIGURE.Transport.Execution.Marked.same_model,
  SHIGURE.Transport.Execution.Marked.middle_eq_app,
  SHIGURE.Transport.Execution.Marked.middle_obs,
  SHIGURE.Transport.Execution.Marked.compose_components,
  SHIGURE.Transport.Execution.Marked.allowed_compose,
  SHIGURE.Transport.Execution.Marked.arrow_compose,
  SHIGURE.Transport.Execution.Marked.value_compose_second,
  SHIGURE.Transport.Execution.Marked.value_compose_first,
  SHIGURE.Transport.Execution.Marked.Step.Comparison,
  SHIGURE.Transport.Execution.Marked.Step.Comparison.ext,
  SHIGURE.Transport.Execution.Marked.Step.Comparison.refl,
  SHIGURE.Transport.Execution.Marked.Step.Comparison.trans,
  SHIGURE.Transport.Execution.Marked.Step.Comparison.atVertex,
  SHIGURE.Transport.Execution.Marked.Step.Comparison.symm,
  SHIGURE.Transport.Execution.Marked.Step.groupoid,
  SHIGURE.Transport.Execution.Marked.presentation,
  SHIGURE.Transport.Execution.Marked.comparisons,
  SHIGURE.Transport.Execution.Marked.edges,
  SHIGURE.Transport.Execution.Marked.sound,
  SHIGURE.Transport.Execution.Marked.relations,
  SHIGURE.Transport.Execution.Marked.Probe.solutions_identification,
  SHIGURE.Transport.Execution.Marked.Probe.identification_comp,
  SHIGURE.Transport.Execution.Marked.Probe.fixed_identification,
  SHIGURE.Transport.Execution.Marked.Probe,
  SHIGURE.Transport.Execution.Marked.Probe.Values,
  SHIGURE.Transport.Execution.Marked.Probe.condition,
  SHIGURE.Transport.Execution.Marked.Probe.measure,
  SHIGURE.Transport.Execution.Marked.Probe.invariant,
  SHIGURE.Transport.Execution.Marked.Probe.compose_value,
  SHIGURE.Transport.Execution.Marked.Probe.compose_mem,
  SHIGURE.Transport.Execution.Marked.Probe.formula,
  SHIGURE.Transport.Execution.Marked.Swap.probe,
  SHIGURE.Transport.Execution.Marked.Swap.point,
  SHIGURE.Transport.Execution.Marked.Swap.identitySolution,
  SHIGURE.Transport.Execution.Marked.Swap.constantSolution,
  SHIGURE.Transport.Execution.Marked.Swap.not_essSurj,
  SHIGURE.Transport.Execution.Marked.diagram,
  SHIGURE.Transport.Execution.Marked.diagramIso,
  SHIGURE.Transport.Execution.Marked.Fixed,
  SHIGURE.Transport.Execution.Marked.fixed,
  SHIGURE.Transport.Execution.Marked.fixed_app,
  SHIGURE.Transport.Execution.Marked.fixed_observation,
  SHIGURE.Transport.Execution.Marked.Probe.forget,
  SHIGURE.Transport.Execution.Marked.Probe.WithFixed,
  SHIGURE.Transport.Execution.Marked.Probe.fixedSolutions,
  SHIGURE.Transport.Execution.Marked.Probe.fixed_solutions_obj,
  SHIGURE.Transport.Execution.Marked.Probe.fixed_solutions_app,
  SHIGURE.Transport.Execution.Marked.Probe.fixed_solutions_map,
  SHIGURE.Transport.Execution.Marked.Probe.solution_observation,
  SHIGURE.Transport.Execution.Marked.Check.probe,
  SHIGURE.Transport.Execution.Marked.Check.condition,
  SHIGURE.Transport.Execution.Marked.Check.admitted,
  SHIGURE.Transport.Execution.Marked.Check.solution,
  SHIGURE.Transport.Execution.Marked.Check.fixedPoint,
  SHIGURE.Transport.Execution.Marked.Check.no_flip,
  SHIGURE.Transport.Execution.Marked.Check.fixed_value,
  SHIGURE.Transport.Execution.Marked.Step.valid_of_arrow,
  SHIGURE.Transport.Execution.Marked.Step.valid_of_comparison,
  SHIGURE.Transport.Execution.Marked.Step.valid_iff,
  SHIGURE.Transport.Execution.Marked.Step.arrow_comm,
  SHIGURE.Transport.Execution.Marked.Step.value_eq,
  SHIGURE.Transport.Execution.Marked.Start,
  SHIGURE.Transport.Execution.Marked.unit,
  SHIGURE.Transport.Execution.Marked.middle,
  SHIGURE.Transport.Execution.Marked.Fits,
  SHIGURE.Transport.Execution.Marked.compose,
  SHIGURE.Transport.Execution.Marked.start,
  SHIGURE.Transport.Execution.Marked.unit_restrict,
  SHIGURE.Transport.Execution.Marked.Fits.keep,
  SHIGURE.Transport.Execution.Marked.compose_restrict,
  SHIGURE.Transport.Execution.Marked.Swap.first,
  SHIGURE.Transport.Execution.Marked.Swap.other,
  SHIGURE.Transport.Execution.Marked.Swap.fits,
  SHIGURE.Transport.Execution.Marked.Swap.fails,
  SHIGURE.Transport.Execution.Marked.Swap.distinct,
  SHIGURE.Transport.Execution.Marked.Swap.not_reflect,
  SHIGURE.Transport.Execution.Marked.steps,
  SHIGURE.Transport.Execution.Marked.restrict,
  SHIGURE.Transport.Execution.Marked.allowed,
  SHIGURE.Transport.Execution.Marked.allowed_restrict,
  SHIGURE.Transport.Execution.Marked.restrict_main,
  SHIGURE.Transport.Execution.Marked.Check.bits,
  SHIGURE.Transport.Execution.Marked.Check.mismatch,
  SHIGURE.Transport.Execution.Marked.Check.unlawful,
  SHIGURE.Transport.Execution.Marked.Check.bad,
  SHIGURE.Transport.Execution.Marked.Check.preserves,
  SHIGURE.Transport.Execution.Marked.Check.invalid,
  SHIGURE.Transport.Execution.Marked.Check.lawful_after,
  SHIGURE.Transport.Execution.Marked.Check.valid_after,
  SHIGURE.Transport.Execution.Marked.Check.good,
  SHIGURE.Transport.Execution.Marked.Check.marked,
  SHIGURE.Transport.Execution.Marked.finite_slots,
  SHIGURE.Transport.Execution.Marked.Step.endpoint_laws,
  SHIGURE.Transport.Execution.Marked.meaning,
  SHIGURE.Transport.Execution.Marked.endpoints,
  SHIGURE.Transport.Execution.Marked.native,
  SHIGURE.Transport.Execution.Marked.Swap.equal_values,
  SHIGURE.Transport.Execution.Marked.Swap.no_lift,
  SHIGURE.Transport.Execution.Marked.rules,
  SHIGURE.Transport.Execution.Marked.reading,
  SHIGURE.Transport.Execution.Marked.Admitted,
  SHIGURE.Transport.Execution.Marked.step,
  SHIGURE.Transport.Execution.Marked.valid,
  SHIGURE.Transport.Execution.Marked.main,
  SHIGURE.Transport.Execution.Marked.main_map,
  SHIGURE.Transport.Execution.Marked.select,
  SHIGURE.Transport.Execution.Marked.select_native,
  SHIGURE.Transport.Execution.Marked.Step.keep,
  SHIGURE.Transport.Execution.Marked.Step.valid_keep,
  SHIGURE.Transport.Execution.Marked.Step.arrow_keep,
  SHIGURE.Transport.Execution.Marked.Step.value_keep,
  SHIGURE.Transport.Execution.Marked.Symbol,
  SHIGURE.Transport.Execution.Marked.shape,
  SHIGURE.Transport.Execution.Marked.data,
  SHIGURE.Transport.Execution.Marked.records,
  SHIGURE.Transport.Execution.Marked.transport,
  SHIGURE.Transport.Execution.Marked.Probe.keep,
  SHIGURE.Transport.Execution.Marked.Probe.project,
  SHIGURE.Transport.Execution.Marked.Probe.maps,
  SHIGURE.Transport.Execution.Marked.Probe.measure_keep,
  SHIGURE.Transport.Execution.Marked.Probe.respects,
  SHIGURE.Transport.Execution.Marked.Probe.Sol,
  SHIGURE.Transport.Execution.Marked.Probe.solutions,
  SHIGURE.Transport.Execution.Marked.Probe.solutions_value,
  SHIGURE.Transport.Execution.Marked.Probe.solutions_record,
  SHIGURE.Transport.Execution.Marked.Probe.solutions_map,
  SHIGURE.Transport.Execution.Marked.State,
  SHIGURE.Transport.Execution.Marked.State.Hom,
  SHIGURE.Transport.Execution.Marked.State.Hom.ext,
  SHIGURE.Transport.Execution.Marked.State.identity,
  SHIGURE.Transport.Execution.Marked.State.comp,
  SHIGURE.Transport.Execution.Marked.State.category,
  SHIGURE.Transport.Execution.Marked.State.atPoint,
  SHIGURE.Transport.Execution.Marked.State.underlying,
  SHIGURE.Transport.Execution.Marked.State.Lawful,
  SHIGURE.Transport.Execution.Marked.State.lawful,
  SHIGURE.Transport.Execution.Marked.State.model,
  SHIGURE.Transport.Execution.Marked.State.vertex,
  SHIGURE.Transport.Execution.Marked.State.transfer,
  SHIGURE.Transport.Execution.Marked.State.realize,
  SHIGURE.Transport.Execution.Marked.State.realizeIso,
  SHIGURE.Transport.Execution.Marked.State.pull,
  SHIGURE.Transport.Execution.Marked.State.lawful_pull,
  SHIGURE.Transport.Execution.Marked.Step,
  SHIGURE.Transport.Execution.Marked.Step.Valid,
  SHIGURE.Transport.Execution.Marked.Step.path,
  SHIGURE.Transport.Execution.Marked.Step.arrow,
  SHIGURE.Transport.Execution.Marked.Step.value,
  SHIGURE.Transport.Execution.Marked.Step.value_src,
  SHIGURE.Transport.Execution.Marked.Swap.same,
  SHIGURE.Transport.Execution.Marked.Swap.same_valid,
  SHIGURE.Transport.Execution.Marked.Swap.collapse,
  SHIGURE.Transport.Execution.Marked.Swap.collapse_invalid,
  SHIGURE.Transport.Execution.Marked.Swap.collapse_valid,
  SHIGURE.Transport.Execution.Marked.Swap.not_in_image,
  SHIGURE.Transport.Execution.Marked.Shape,
  SHIGURE.Transport.Execution.Marked.Slot,
  SHIGURE.Transport.Execution.Marked.root,
  SHIGURE.Transport.Execution.Marked.Tree,
  SHIGURE.Transport.Execution.Marked.Tree.main,
  SHIGURE.Transport.Execution.Marked.Tree.single,
  SHIGURE.Transport.Execution.Marked.Tree.join,
  SHIGURE.Transport.Execution.Marked.Tree.send,
  SHIGURE.Transport.Execution.Marked.Tree.send_join,
  SHIGURE.Transport.Execution.Marked.Tree.Hom,
  SHIGURE.Transport.Execution.Marked.Tree.identity,
  SHIGURE.Transport.Execution.Marked.Tree.comp,
  SHIGURE.Transport.Execution.Marked.Tree.reverse,
  SHIGURE.Transport.Execution.Marked.Tree.groupoid,
  SHIGURE.Transport.Execution.Marked.Raw,
  SHIGURE.Transport.Execution.Marked.Tree.top,
  SHIGURE.Transport.Execution.Marked.Tree.project,
  SHIGURE.Transport.Execution.Marked.Tree.sendHom,
  SHIGURE.Transport.Execution.Marked.Tree.map,
  SHIGURE.Transport.Execution.Marked.Tree.map_top,
  SHIGURE.Transport.Execution.Marked.Tree.no_join_single,
  SHIGURE.Transport.Execution.Marked.Tree.map_id,
  SHIGURE.Transport.Execution.Marked.Tree.map_comp,
  SHIGURE.Transport.Execution.Marked.restrict_comp,
  SHIGURE.Transport.Execution.Marked.restrict_id,
  SHIGURE.Transport.Execution.Marked.alongStart,
  SHIGURE.Transport.Execution.Marked.start_comp,
  SHIGURE.Transport.Execution.Marked.project_comp
]

end SHIGURE.AxiomAudit.Part5ProtocolSolutions

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ProtocolSolutions
