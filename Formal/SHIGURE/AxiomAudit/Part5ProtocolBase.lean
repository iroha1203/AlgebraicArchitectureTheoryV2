import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCompare
import Formal.SHIGURE.Part5.Transport.ProtocolBaseComposition
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopy
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyCharts
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyComp
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyComparison
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyEnds
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyEndsTest
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyFailure
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyGlue
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyNonsplit
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyProtocol
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyRoutes
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplit
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitFailure
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitFixed
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitIso
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitKeep
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitPull
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitSolutions
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitSquare
import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixed
import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixedIdentification
import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixedRecords
import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixedRoutes
import Formal.SHIGURE.Part5.Transport.ProtocolBaseFixedSquare
import Formal.SHIGURE.Part5.Transport.ProtocolBaseInterchange
import Formal.SHIGURE.Part5.Transport.ProtocolBaseJoin
import Formal.SHIGURE.Part5.Transport.ProtocolBaseLoop
import Formal.SHIGURE.Part5.Transport.ProtocolBaseReading
import Formal.SHIGURE.Part5.Transport.ProtocolBaseRoutes
import Formal.SHIGURE.Part5.Transport.ProtocolBaseSolutions
import Formal.SHIGURE.Part5.Transport.ProtocolBaseSquare
import Formal.SHIGURE.Part5.Transport.ProtocolBaseState
import Formal.SHIGURE.Part5.Transport.ProtocolBaseStep
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensor
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensorComparison
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensorFailure
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensorMark
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensorRoutes
import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensorTest
import Formal.SHIGURE.Part5.Transport.ProtocolBaseValues

/-! # 第14章 §14.5　protocol の係数変更と辺の忘却の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ProtocolBase

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Execution.Marked.Change.stateIso,
  SHIGURE.Transport.Execution.Marked.Change.stateIso_hom,
  SHIGURE.Transport.Execution.Marked.Change.stateIso_inv,
  SHIGURE.Transport.Execution.Marked.Change.compare_path,
  SHIGURE.Transport.Execution.Marked.Change.compare_obs,
  SHIGURE.Transport.Execution.Marked.Change.compare_map,
  SHIGURE.Transport.Execution.Marked.Change.compare_model,
  SHIGURE.Transport.Execution.Marked.Change.compare_h,
  SHIGURE.Transport.Execution.Marked.Change.compare_left,
  SHIGURE.Transport.Execution.Marked.Change.compare_right,
  SHIGURE.Transport.Execution.Marked.Change.compare_mark,
  SHIGURE.Transport.Execution.Marked.Change.compare_value,
  SHIGURE.Transport.Execution.Marked.Change.stateIso_pull,
  SHIGURE.Transport.Execution.Marked.Change.compare_pull,
  SHIGURE.Transport.Execution.Marked.Change.compare_steps,
  SHIGURE.Transport.Execution.Marked.Change.compare_keep,
  SHIGURE.Transport.Execution.Marked.Change.twice,
  SHIGURE.Transport.Execution.Marked.Change.twice_apply,
  SHIGURE.Transport.Execution.Marked.Change.one_id,
  SHIGURE.Transport.Execution.Marked.Change.one_comp,
  SHIGURE.Transport.Execution.Marked.Change.raw_id,
  SHIGURE.Transport.Execution.Marked.Change.raw_comp,
  SHIGURE.Transport.Execution.Marked.Change.initial_comp,
  SHIGURE.Transport.Execution.Marked.Change.region_comp,
  SHIGURE.Transport.Execution.Marked.Change.Copy.sections,
  SHIGURE.Transport.Execution.Marked.Change.Copy.pull,
  SHIGURE.Transport.Execution.Marked.Change.Copy.carrier,
  SHIGURE.Transport.Execution.Marked.Change.Copy.mark,
  SHIGURE.Transport.Execution.Marked.Change.Copy.mark_constant,
  SHIGURE.Transport.Execution.Marked.Change.Copy.mark_chart,
  SHIGURE.Transport.Execution.Marked.Change.Copy.arrow,
  SHIGURE.Transport.Execution.Marked.Change.Copy.charts,
  SHIGURE.Transport.Execution.Marked.Change.Copy.affine,
  SHIGURE.Transport.Execution.Marked.Change.Copy.composite,
  SHIGURE.Transport.Execution.Marked.Change.Copy.mark_id,
  SHIGURE.Transport.Execution.Marked.Change.Copy.mark_comp,
  SHIGURE.Transport.Execution.Marked.Change.Copy.value_id,
  SHIGURE.Transport.Execution.Marked.Change.Copy.mark_value_comp,
  SHIGURE.Transport.Execution.Marked.Change.Copy.ends,
  SHIGURE.Transport.Execution.Marked.Change.Copy.ends_unit,
  SHIGURE.Transport.Execution.Marked.Change.Copy.ends_compose,
  SHIGURE.Transport.Execution.Marked.Change.Copy.onCopies,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.allValues,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.witnessAt,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.positive,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.negative,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.base,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.pair,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.flip,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.collapse,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.observed,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.twice,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.different,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.loses,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.not_full,
  SHIGURE.Transport.Execution.Marked.Change.Copy.sheaf,
  SHIGURE.Transport.Execution.Marked.Change.Copy.glue,
  SHIGURE.Transport.Execution.Marked.Change.Copy.restrict_glue,
  SHIGURE.Transport.Execution.Marked.Change.Copy.map_glue,
  SHIGURE.Transport.Execution.Marked.Change.Copy.separated,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.base,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.probe,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.no_point,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.lift,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.diagram,
  SHIGURE.Transport.Execution.Marked.Change.Copy.RealTest.failure,
  SHIGURE.Transport.Execution.Marked.Change.Copy.solutions,
  SHIGURE.Transport.Execution.Marked.Change.Copy.mark_send,
  SHIGURE.Transport.Execution.Marked.Change.Copy.value,
  SHIGURE.Transport.Execution.Marked.Change.Copy.comparison_glue,
  SHIGURE.Transport.Execution.Marked.Change.Copy.observation_glue,
  SHIGURE.Transport.Execution.Marked.Change.Copy.solutionIso,
  SHIGURE.Transport.Execution.Marked.Change.Copy.labels,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Chart,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split,
  SHIGURE.Transport.Execution.Marked.Change.Copy.constantChart,
  SHIGURE.Transport.Execution.Marked.Change.Copy.constant_split,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.paths_flip,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.split_loop,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Failure.split_not_full,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_endpoint,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_fixed,
  SHIGURE.Transport.Execution.Marked.Change.Copy.fixed_across_split,
  SHIGURE.Transport.Execution.Marked.Change.Copy.fixed_down_split,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Chart.ofIso,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_isClosedUnderIsomorphisms,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_iff_of_iso,
  SHIGURE.Transport.Execution.Marked.Change.Copy.ends_iff_of_comparison,
  SHIGURE.Transport.Execution.Marked.Change.Copy.onCopies_iff_of_comparison,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_iff_fixed,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Chart.reindex,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_reindex,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_select,
  SHIGURE.Transport.Execution.Marked.Change.Copy.ends_keep,
  SHIGURE.Transport.Execution.Marked.Change.Copy.pullIso,
  SHIGURE.Transport.Execution.Marked.Change.Copy.onPiece,
  SHIGURE.Transport.Execution.Marked.Change.Copy.onPiece_app,
  SHIGURE.Transport.Execution.Marked.Change.Copy.pasting,
  SHIGURE.Transport.Execution.Marked.Change.Copy.pull_labels,
  SHIGURE.Transport.Execution.Marked.Change.Copy.pull_observation,
  SHIGURE.Transport.Execution.Marked.Change.Copy.Chart.change,
  SHIGURE.Transport.Execution.Marked.Change.Copy.split_pull,
  SHIGURE.Transport.Execution.Marked.Change.Copy.selectSplit,
  SHIGURE.Transport.Execution.Marked.Change.Copy.modelsSplit,
  SHIGURE.Transport.Execution.Marked.Change.Copy.ends_send,
  SHIGURE.Transport.Execution.Marked.Change.Copy.keepSolutions,
  SHIGURE.Transport.Execution.Marked.Change.Copy.pullSolutions,
  SHIGURE.Transport.Execution.Marked.Change.Copy.fullIso,
  SHIGURE.Transport.Execution.Marked.Change.Copy.keepPull,
  SHIGURE.Transport.Execution.Marked.Change.Copy.pullKeep,
  SHIGURE.Transport.Execution.Marked.Change.Copy.splitSolutionIso,
  SHIGURE.Transport.Execution.Marked.Change.diagramIso,
  SHIGURE.Transport.Execution.Marked.Change.fixed,
  SHIGURE.Transport.Execution.Marked.Change.fixed_app,
  SHIGURE.Transport.Execution.Marked.Change.fixed_map,
  SHIGURE.Transport.Execution.Marked.Change.fixedSolutions,
  SHIGURE.Transport.Execution.Marked.Change.fixed_solutions_obj,
  SHIGURE.Transport.Execution.Marked.Change.fixed_identification,
  SHIGURE.Transport.Execution.Marked.Change.fixed_observation,
  SHIGURE.Transport.Execution.Marked.Change.fixed_solutions_map,
  SHIGURE.Transport.Execution.Marked.Change.fixed_identification_square,
  SHIGURE.Transport.Execution.Marked.Change.fixed_keep_app,
  SHIGURE.Transport.Execution.Marked.Change.recordsAcross,
  SHIGURE.Transport.Execution.Marked.Change.recordsDown,
  SHIGURE.Transport.Execution.Marked.Change.records_iso_square,
  SHIGURE.Transport.Execution.Marked.Change.records_map_square,
  SHIGURE.Transport.Execution.Marked.Change.fixedAcross,
  SHIGURE.Transport.Execution.Marked.Change.fixedDown,
  SHIGURE.Transport.Execution.Marked.Change.fixed_objects,
  SHIGURE.Transport.Execution.Marked.Change.fixed_endpoint_square,
  SHIGURE.Transport.Execution.Marked.Change.fixed_iso_square,
  SHIGURE.Transport.Execution.Marked.Change.fixed_arrows,
  SHIGURE.Transport.Execution.Marked.Change.interchange,
  SHIGURE.Transport.Execution.Marked.Change.interchange_record,
  SHIGURE.Transport.Execution.Marked.Change.initial,
  SHIGURE.Transport.Execution.Marked.Change.unit_map,
  SHIGURE.Transport.Execution.Marked.Change.middle_map,
  SHIGURE.Transport.Execution.Marked.Change.fits,
  SHIGURE.Transport.Execution.Marked.Change.compose_map,
  SHIGURE.Transport.Execution.Marked.Change.Loop.action,
  SHIGURE.Transport.Execution.Marked.Change.Loop.obs,
  SHIGURE.Transport.Execution.Marked.Change.Loop.edge,
  SHIGURE.Transport.Execution.Marked.Change.Loop.model,
  SHIGURE.Transport.Execution.Marked.Change.Loop.record,
  SHIGURE.Transport.Execution.Marked.Change.Loop.loses,
  SHIGURE.Transport.Execution.Marked.Change.Loop.not_full,
  SHIGURE.Transport.Execution.Marked.Change.ruleMap,
  SHIGURE.Transport.Execution.Marked.Change.comparisons,
  SHIGURE.Transport.Execution.Marked.Change.edges,
  SHIGURE.Transport.Execution.Marked.Change.sound,
  SHIGURE.Transport.Execution.Marked.Change.reading,
  SHIGURE.Transport.Execution.Marked.Change.main_map,
  SHIGURE.Transport.Execution.Marked.Change.across,
  SHIGURE.Transport.Execution.Marked.Change.down,
  SHIGURE.Transport.Execution.Marked.Change.objects,
  SHIGURE.Transport.Execution.Marked.Change.raw_map,
  SHIGURE.Transport.Execution.Marked.Change.arrows,
  SHIGURE.Transport.Execution.Marked.Change.identification,
  SHIGURE.Transport.Execution.Marked.Change.respects,
  SHIGURE.Transport.Execution.Marked.Change.solutions,
  SHIGURE.Transport.Execution.Marked.Change.solutions_value,
  SHIGURE.Transport.Execution.Marked.Change.solutions_identification,
  SHIGURE.Transport.Execution.Marked.Change.solutions_map,
  SHIGURE.Transport.Execution.Marked.Change.model_square,
  SHIGURE.Transport.Execution.Marked.Change.state_square,
  SHIGURE.Transport.Execution.Marked.Change.one_square,
  SHIGURE.Transport.Execution.Marked.Change.raw_square,
  SHIGURE.Transport.Execution.Marked.Change.initial_square,
  SHIGURE.Transport.Execution.Marked.Change.regions,
  SHIGURE.Transport.Execution.Marked.Change.regions_map,
  SHIGURE.Transport.Execution.Marked.Change.values_square,
  SHIGURE.Transport.Execution.Marked.Change.states,
  SHIGURE.Transport.Execution.Marked.Change.lawful,
  SHIGURE.Transport.Execution.Marked.Change.models,
  SHIGURE.Transport.Execution.Marked.Change.realize_map,
  SHIGURE.Transport.Execution.Marked.Change.point,
  SHIGURE.Transport.Execution.Marked.Change.send,
  SHIGURE.Transport.Execution.Marked.Change.valid_send,
  SHIGURE.Transport.Execution.Marked.Change.value_send,
  SHIGURE.Transport.Execution.Marked.Change.one,
  SHIGURE.Transport.Execution.Marked.Change.raw,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.solutions,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.edge,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.value_id,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.mark_value_comp,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Failure.pair,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Failure.flip,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Failure.projection,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Failure.different,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Failure.loses,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Failure.not_full,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.points,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.mark,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.mark_id,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.mark_comp,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.solutionIso,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.observation,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.probe,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.startOne,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.witnessOne,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.extend,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.region,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.maps_one,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.miss,
  SHIGURE.Transport.Execution.Marked.Change.Tensor.Test.commute,
  SHIGURE.Transport.Execution.Marked.Change.endpoints,
  SHIGURE.Transport.Execution.Marked.Change.target,
  SHIGURE.Transport.Execution.Marked.Change.values,
  SHIGURE.Transport.Execution.Marked.Change.measure,
  SHIGURE.Transport.Execution.Marked.Change.maps
]

end SHIGURE.AxiomAudit.Part5ProtocolBase

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ProtocolBase
