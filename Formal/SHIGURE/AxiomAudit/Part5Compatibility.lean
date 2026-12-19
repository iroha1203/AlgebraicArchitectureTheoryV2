import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.CompatibilityAcross
import Formal.SHIGURE.Part5.Transport.CompatibilityAction
import Formal.SHIGURE.Part5.Transport.CompatibilityArrow
import Formal.SHIGURE.Part5.Transport.CompatibilityAssemble
import Formal.SHIGURE.Part5.Transport.CompatibilityBoth
import Formal.SHIGURE.Part5.Transport.CompatibilityCandidate
import Formal.SHIGURE.Part5.Transport.CompatibilityContext
import Formal.SHIGURE.Part5.Transport.CompatibilityCut
import Formal.SHIGURE.Part5.Transport.CompatibilityDiagram
import Formal.SHIGURE.Part5.Transport.CompatibilityEndpointPlan
import Formal.SHIGURE.Part5.Transport.CompatibilityEndpointRow
import Formal.SHIGURE.Part5.Transport.CompatibilityEndpoints
import Formal.SHIGURE.Part5.Transport.CompatibilityExample
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalChange
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalEndpoints
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalEquality
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalMixed
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalPaths
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalRestriction
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalSquare
import Formal.SHIGURE.Part5.Transport.CompatibilityFixed
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedInput
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedMarks
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedPaste
import Formal.SHIGURE.Part5.Transport.CompatibilityFunctor
import Formal.SHIGURE.Part5.Transport.CompatibilityFurther
import Formal.SHIGURE.Part5.Transport.CompatibilityImage
import Formal.SHIGURE.Part5.Transport.CompatibilityInputImage
import Formal.SHIGURE.Part5.Transport.CompatibilityInputPlan
import Formal.SHIGURE.Part5.Transport.CompatibilityInterface
import Formal.SHIGURE.Part5.Transport.CompatibilityIterated
import Formal.SHIGURE.Part5.Transport.CompatibilityKeep
import Formal.SHIGURE.Part5.Transport.CompatibilityLift
import Formal.SHIGURE.Part5.Transport.CompatibilityMarks
import Formal.SHIGURE.Part5.Transport.CompatibilityMeaning
import Formal.SHIGURE.Part5.Transport.CompatibilityNames
import Formal.SHIGURE.Part5.Transport.CompatibilityNaming
import Formal.SHIGURE.Part5.Transport.CompatibilityNarrow
import Formal.SHIGURE.Part5.Transport.CompatibilityOrigin
import Formal.SHIGURE.Part5.Transport.CompatibilityOriginMap
import Formal.SHIGURE.Part5.Transport.CompatibilityPathTheory
import Formal.SHIGURE.Part5.Transport.CompatibilityPlanProjection
import Formal.SHIGURE.Part5.Transport.CompatibilityPlanRows
import Formal.SHIGURE.Part5.Transport.CompatibilityPlanVertex
import Formal.SHIGURE.Part5.Transport.CompatibilityPointLaws
import Formal.SHIGURE.Part5.Transport.CompatibilityProper
import Formal.SHIGURE.Part5.Transport.CompatibilityRecover
import Formal.SHIGURE.Part5.Transport.CompatibilityRepresentatives
import Formal.SHIGURE.Part5.Transport.CompatibilityRetained
import Formal.SHIGURE.Part5.Transport.CompatibilityRouteFailure
import Formal.SHIGURE.Part5.Transport.CompatibilityRouteTest
import Formal.SHIGURE.Part5.Transport.CompatibilityRow
import Formal.SHIGURE.Part5.Transport.CompatibilityRowArrow
import Formal.SHIGURE.Part5.Transport.CompatibilityRowChange
import Formal.SHIGURE.Part5.Transport.CompatibilityRowPaste
import Formal.SHIGURE.Part5.Transport.CompatibilitySameProgram
import Formal.SHIGURE.Part5.Transport.CompatibilitySelection
import Formal.SHIGURE.Part5.Transport.CompatibilitySides
import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part5.Transport.CompatibilitySwap
import Formal.SHIGURE.Part5.Transport.CompatibilitySwapBoundary
import Formal.SHIGURE.Part5.Transport.CompatibilitySwapModel
import Formal.SHIGURE.Part5.Transport.CompatibilitySwapSupport
import Formal.SHIGURE.Part5.Transport.CompatibilityTower
import Formal.SHIGURE.Part5.Transport.CompatibilityValueInputs
import Formal.SHIGURE.Part5.Transport.CompatibilityValueMaps
import Formal.SHIGURE.Part5.Transport.CompatibilityValueObservations
import Formal.SHIGURE.Part5.Transport.CompatibilityValuePull
import Formal.SHIGURE.Part5.Transport.CompatibilityValueSquare
import Formal.SHIGURE.Part5.Transport.CompatibilityVertexLink
import Formal.SHIGURE.Part5.Transport.CompatibilityWritten

/-! # 第14章 §14.5　意味射・固定図式と多項式値の係数変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Compatibility

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Constraint.Compatibility.Supported.across_natural,
  SHIGURE.Transport.Constraint.Compatibility.Supported.across_input,
  SHIGURE.Transport.Constraint.Compatibility.Supported.across_image,
  SHIGURE.Transport.Constraint.Compatibility.change_unit,
  SHIGURE.Transport.Constraint.Compatibility.change_comp,
  SHIGURE.Transport.Constraint.Compatibility.fixed_unit,
  SHIGURE.Transport.Constraint.Compatibility.fixed_comp,
  SHIGURE.Transport.Constraint.Compatibility.arrow,
  SHIGURE.Transport.Constraint.Compatibility.edge,
  SHIGURE.Transport.Constraint.Compatibility.Supported.assemble,
  SHIGURE.Transport.Constraint.Compatibility.Supported.changeRing,
  SHIGURE.Transport.Constraint.Compatibility.Supported.changeRing_diagram,
  SHIGURE.Transport.Constraint.Compatibility.Supported.atSide,
  SHIGURE.Transport.Constraint.Compatibility.Supported.place,
  SHIGURE.Transport.Constraint.Compatibility.Supported.both,
  SHIGURE.Transport.Constraint.Compatibility.Supported.both_left,
  SHIGURE.Transport.Constraint.Compatibility.Supported.both_right,
  SHIGURE.Transport.Constraint.Compatibility.Supported.both_across,
  SHIGURE.Transport.Constraint.Compatibility.candidate,
  SHIGURE.Transport.Constraint.Compatibility.contextual,
  SHIGURE.Transport.Constraint.Compatibility.realize_context,
  SHIGURE.Transport.Constraint.Compatibility.Supported.original,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cutModel,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cutPoint,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cutPoint_injective,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cutAct,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cut_points,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cut,
  SHIGURE.Transport.Constraint.Compatibility.realization,
  SHIGURE.Transport.Constraint.Compatibility.execution,
  SHIGURE.Transport.Constraint.Compatibility.diagrams_eq,
  SHIGURE.Transport.Constraint.Compatibility.Supported.via_cut,
  SHIGURE.Transport.Constraint.Compatibility.Supported.endpoint_source,
  SHIGURE.Transport.Constraint.Compatibility.Supported.endpoint_plan,
  SHIGURE.Transport.Constraint.Compatibility.Supported.letter,
  SHIGURE.Transport.Constraint.Compatibility.Supported.letter_obj,
  SHIGURE.Transport.Constraint.Compatibility.Supported.read_standard,
  SHIGURE.Transport.Constraint.Compatibility.Supported.endpoint_row,
  SHIGURE.Transport.Constraint.Compatibility.source,
  SHIGURE.Transport.Constraint.Compatibility.target,
  SHIGURE.Transport.Constraint.Compatibility.meaning_eq,
  SHIGURE.Transport.Constraint.Compatibility.Example.input,
  SHIGURE.Transport.Constraint.Compatibility.Example.twice,
  SHIGURE.Transport.Constraint.Compatibility.Example.evaluation,
  SHIGURE.Transport.Constraint.Compatibility.Example.not_reflected,
  SHIGURE.Transport.Constraint.Compatibility.Example.model,
  SHIGURE.Transport.Constraint.Compatibility.Example.over,
  SHIGURE.Transport.Constraint.Compatibility.Example.fixed,
  SHIGURE.Transport.Constraint.Compatibility.External.changeIso,
  SHIGURE.Transport.Constraint.Compatibility.External.changeIso_app,
  SHIGURE.Transport.Constraint.Compatibility.External.changeIso_base,
  SHIGURE.Transport.Constraint.Compatibility.External.endpoint_change_heq,
  SHIGURE.Transport.Constraint.Compatibility.External.heq_of_square,
  SHIGURE.Transport.Constraint.Compatibility.External.mixed_eq,
  SHIGURE.Transport.Constraint.Compatibility.External.restrictIso_change_heq,
  SHIGURE.Transport.Constraint.Compatibility.External.mixed,
  SHIGURE.Transport.Constraint.Compatibility.External.mixed_app,
  SHIGURE.Transport.Constraint.Compatibility.External.theory_path,
  SHIGURE.Transport.Constraint.Compatibility.External.includePoint,
  SHIGURE.Transport.Constraint.Compatibility.External.includePoint_injective,
  SHIGURE.Transport.Constraint.Compatibility.External.includePoint_path,
  SHIGURE.Transport.Constraint.Compatibility.External.vertex,
  SHIGURE.Transport.Constraint.Compatibility.External.vertex_base,
  SHIGURE.Transport.Constraint.Compatibility.External.vertex_points,
  SHIGURE.Transport.Constraint.Compatibility.External.vertex_naturality,
  SHIGURE.Transport.Constraint.Compatibility.External.restrictIso,
  SHIGURE.Transport.Constraint.Compatibility.External.restrictIso_app,
  SHIGURE.Transport.Constraint.Compatibility.External.restrict_change_app,
  SHIGURE.Transport.Constraint.Compatibility.External.restrictIso_change,
  SHIGURE.Transport.Constraint.Compatibility.all_eq,
  SHIGURE.Transport.Constraint.Compatibility.select_eq,
  SHIGURE.Transport.Constraint.Compatibility.Supported.inputRow,
  SHIGURE.Transport.Constraint.Compatibility.Supported.input_original,
  SHIGURE.Transport.Constraint.Compatibility.Supported.input_image,
  SHIGURE.Transport.Constraint.Compatibility.Supported.input_square,
  SHIGURE.Transport.Constraint.Compatibility.fixed_map,
  SHIGURE.Transport.Constraint.Compatibility.fixed_map_id,
  SHIGURE.Transport.Constraint.Compatibility.fixed_map_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.across_paste,
  SHIGURE.Transport.Constraint.Compatibility.Supported.fixed_unit,
  SHIGURE.Transport.Constraint.Compatibility.Supported.fixed_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.fixed_cut,
  SHIGURE.Transport.Constraint.Compatibility.admitted_id,
  SHIGURE.Transport.Constraint.Compatibility.admitted_comp,
  SHIGURE.Transport.Constraint.Compatibility.move_id,
  SHIGURE.Transport.Constraint.Compatibility.move_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.furtherModel,
  SHIGURE.Transport.Constraint.Compatibility.Supported.furtherPoint,
  SHIGURE.Transport.Constraint.Compatibility.Supported.furtherPoint_injective,
  SHIGURE.Transport.Constraint.Compatibility.Supported.furtherAct,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_points,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further,
  SHIGURE.Transport.Constraint.Compatibility.image,
  SHIGURE.Transport.Constraint.Compatibility.reflect,
  SHIGURE.Transport.Constraint.Compatibility.Supported.across_equal,
  SHIGURE.Transport.Constraint.Compatibility.Supported.selected_image,
  SHIGURE.Transport.Constraint.Compatibility.Supported.input_admitted,
  SHIGURE.Transport.Constraint.Compatibility.Supported.modelOf,
  SHIGURE.Transport.Constraint.Compatibility.Supported.chosenRecord,
  SHIGURE.Transport.Constraint.Compatibility.Supported.input_left,
  SHIGURE.Transport.Constraint.Compatibility.Supported.admitted_cut,
  SHIGURE.Transport.Constraint.Compatibility.Supported.input_plan,
  SHIGURE.Transport.Constraint.Compatibility.external_image,
  SHIGURE.Transport.Constraint.Compatibility.admitted_image,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cut_further,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_id,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cut_keep,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_keep,
  SHIGURE.Transport.Constraint.Compatibility.Supported.readChange,
  SHIGURE.Transport.Constraint.Compatibility.Supported.readChange_points,
  SHIGURE.Transport.Constraint.Compatibility.component,
  SHIGURE.Transport.Constraint.Compatibility.conjugate,
  SHIGURE.Transport.Constraint.Compatibility.push,
  SHIGURE.Transport.Constraint.Compatibility.push_comp,
  SHIGURE.Transport.Constraint.Compatibility.meaning_unit,
  SHIGURE.Transport.Constraint.Compatibility.meaning_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.reframe,
  SHIGURE.Transport.Constraint.Compatibility.Supported.reframeIso,
  SHIGURE.Transport.Constraint.Compatibility.Supported.byName,
  SHIGURE.Transport.Constraint.Compatibility.Supported.byNameIso,
  SHIGURE.Transport.Constraint.Compatibility.Supported.vertex,
  SHIGURE.Transport.Constraint.Compatibility.Supported.vertex_model,
  SHIGURE.Transport.Constraint.Compatibility.Supported.present,
  SHIGURE.Transport.Constraint.Compatibility.Supported.present_diagram,
  SHIGURE.Transport.Constraint.Compatibility.Supported.presentIso,
  SHIGURE.Transport.Constraint.Compatibility.Supported.presentation,
  SHIGURE.Transport.Constraint.Compatibility.Supported.presentationRelEmpty,
  SHIGURE.Transport.Constraint.Compatibility.Supported.presentationPartialEmpty,
  SHIGURE.Transport.Constraint.Compatibility.Supported.namedTheory,
  SHIGURE.Transport.Constraint.Compatibility.Supported.tag,
  SHIGURE.Transport.Constraint.Compatibility.Supported.untag,
  SHIGURE.Transport.Constraint.Compatibility.Supported.tag_untag,
  SHIGURE.Transport.Constraint.Compatibility.Supported.untag_tag,
  SHIGURE.Transport.Constraint.Compatibility.Supported.named,
  SHIGURE.Transport.Constraint.Compatibility.Supported.naming,
  SHIGURE.Transport.Constraint.Compatibility.Supported.naming_hom_points,
  SHIGURE.Transport.Constraint.Compatibility.Supported.naming_inv_points,
  SHIGURE.Transport.Constraint.Compatibility.nativeIso,
  SHIGURE.Transport.Constraint.Compatibility.narrow_unit,
  SHIGURE.Transport.Constraint.Compatibility.narrow_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.route,
  SHIGURE.Transport.Constraint.Compatibility.Supported.route_exists,
  SHIGURE.Transport.Constraint.Compatibility.Supported.startAt,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Origin,
  SHIGURE.Transport.Constraint.Compatibility.Supported.from_path,
  SHIGURE.Transport.Constraint.Compatibility.Supported.path_map,
  SHIGURE.Transport.Constraint.Compatibility.Supported.supported_eq,
  SHIGURE.Transport.Constraint.Compatibility.Supported.origin_map,
  SHIGURE.Transport.Constraint.Compatibility.Supported.pathsRel,
  SHIGURE.Transport.Constraint.Compatibility.Supported.pathsPartial,
  SHIGURE.Transport.Constraint.Compatibility.Supported.pathFamily,
  SHIGURE.Transport.Constraint.Compatibility.Supported.path_theory,
  SHIGURE.Transport.Constraint.Compatibility.Supported.origin_obj,
  SHIGURE.Transport.Constraint.Compatibility.Supported.plan_projection,
  SHIGURE.Transport.Constraint.Compatibility.Supported.projection,
  SHIGURE.Transport.Constraint.Compatibility.Supported.plan_rows,
  SHIGURE.Transport.Constraint.Compatibility.Supported.atVertex,
  SHIGURE.Transport.Constraint.Compatibility.Supported.plan_vertex,
  SHIGURE.Transport.Constraint.Compatibility.Supported.ofActions,
  SHIGURE.Transport.Constraint.Compatibility.Example.actual,
  SHIGURE.Transport.Constraint.Compatibility.Example.kept,
  SHIGURE.Transport.Constraint.Compatibility.Example.excluded,
  SHIGURE.Transport.Constraint.Compatibility.Example.both,
  SHIGURE.Transport.Constraint.Compatibility.Supported.base_match,
  SHIGURE.Transport.Constraint.Compatibility.Supported.byName_points,
  SHIGURE.Transport.Constraint.Compatibility.Supported.recover,
  SHIGURE.Transport.Constraint.Compatibility.Supported.trees,
  SHIGURE.Transport.Constraint.Compatibility.Supported.theory,
  SHIGURE.Transport.Constraint.Compatibility.Supported.pick,
  SHIGURE.Transport.Constraint.Compatibility.Supported.pick_eq,
  SHIGURE.Transport.Constraint.Compatibility.Supported.choices,
  SHIGURE.Transport.Constraint.Compatibility.Supported.choicesRel,
  SHIGURE.Transport.Constraint.Compatibility.Supported.choicesPartial,
  SHIGURE.Transport.Constraint.Compatibility.Supported.choices_eq,
  SHIGURE.Transport.Constraint.Compatibility.Supported.ambient,
  SHIGURE.Transport.Constraint.Compatibility.Supported.retained,
  SHIGURE.Transport.Constraint.Compatibility.Supported.inc,
  SHIGURE.Transport.Constraint.Compatibility.Supported.retained_match,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cyclic,
  SHIGURE.Transport.Constraint.Compatibility.Supported.lost_identification,
  SHIGURE.Transport.Constraint.Compatibility.Supported.all_paths,
  SHIGURE.Transport.Constraint.Compatibility.Supported.observation_paths,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Row,
  SHIGURE.Transport.Constraint.Compatibility.Supported.diagram,
  SHIGURE.Transport.Constraint.Compatibility.Supported.display,
  SHIGURE.Transport.Constraint.Compatibility.Supported.row_ext,
  SHIGURE.Transport.Constraint.Compatibility.Supported.rowIso_arrow_change,
  SHIGURE.Transport.Constraint.Compatibility.Supported.arrow_trans,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_change_unit_arrow,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_change_comp_arrow,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cut_change_comp_arrow,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cut_change,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_change,
  SHIGURE.Transport.Constraint.Compatibility.Supported.rowIso,
  SHIGURE.Transport.Constraint.Compatibility.Supported.rowIso_trans,
  SHIGURE.Transport.Constraint.Compatibility.Supported.rowIso_change,
  SHIGURE.Transport.Constraint.Compatibility.Supported.rowIso_paste,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_change_unit,
  SHIGURE.Transport.Constraint.Compatibility.Supported.further_change_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.cut_change_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.same_program,
  SHIGURE.Transport.Constraint.Compatibility.Supported.keptTheory,
  SHIGURE.Transport.Constraint.Compatibility.Supported.kept_eq,
  SHIGURE.Transport.Constraint.Compatibility.selection_unit,
  SHIGURE.Transport.Constraint.Compatibility.selection_comp,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Sides,
  SHIGURE.Transport.Constraint.Compatibility.Supported.side,
  SHIGURE.Transport.Constraint.Compatibility.Supported.bridge,
  SHIGURE.Transport.Constraint.Compatibility.Supported.across,
  SHIGURE.Transport.Constraint.Compatibility.Supported.across_map,
  SHIGURE.Transport.Constraint.Compatibility.strict_iso,
  SHIGURE.Transport.Constraint.Compatibility.paste,
  SHIGURE.Transport.Constraint.Compatibility.right,
  SHIGURE.Transport.Constraint.Compatibility.left,
  SHIGURE.Transport.Constraint.Compatibility.of_app,
  SHIGURE.Transport.Constraint.Compatibility.unique,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.Index,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.pres,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.flipAt,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.flip_twice,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.rename,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.compare,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.family,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.noRelation,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.noPartial,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.labels,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.no_extension,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.lines,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.along,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.edge,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.edge_points,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.sample,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.one,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.closed_of_sorts,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.kept,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.missing,
  SHIGURE.Transport.Constraint.Compatibility.Supported.Swap.changed,
  SHIGURE.Transport.Constraint.Compatibility.unit,
  SHIGURE.Transport.Constraint.Compatibility.via,
  SHIGURE.Transport.Constraint.Compatibility.tower,
  SHIGURE.Transport.Constraint.Compatibility.rawRead,
  SHIGURE.Transport.Constraint.Compatibility.rawRead_normal,
  SHIGURE.Transport.Constraint.Compatibility.selectedInputs,
  SHIGURE.Transport.Constraint.Compatibility.rawRead_select,
  SHIGURE.Transport.Constraint.Compatibility.read_select,
  SHIGURE.Transport.Constraint.Compatibility.read_select_map,
  SHIGURE.Transport.Constraint.Compatibility.values_id,
  SHIGURE.Transport.Constraint.Compatibility.regionMap,
  SHIGURE.Transport.Constraint.Compatibility.regionMap_val,
  SHIGURE.Transport.Constraint.Compatibility.regionMap_id,
  SHIGURE.Transport.Constraint.Compatibility.regionMap_comp,
  SHIGURE.Transport.Constraint.Compatibility.scalar_square,
  SHIGURE.Transport.Constraint.Compatibility.values_square,
  SHIGURE.Transport.Constraint.Compatibility.evaluate_square,
  SHIGURE.Transport.Constraint.Compatibility.regionMap_square,
  SHIGURE.Transport.Constraint.Compatibility.read_pull,
  SHIGURE.Transport.Constraint.Compatibility.pullObservation,
  SHIGURE.Transport.Constraint.Compatibility.output_pull,
  SHIGURE.Transport.Constraint.Compatibility.selectedObservation,
  SHIGURE.Transport.Constraint.Compatibility.fixed_after_pull,
  SHIGURE.Transport.Constraint.Compatibility.pullObservation_selected,
  SHIGURE.Transport.Constraint.Compatibility.selectedObservation_pull,
  SHIGURE.Transport.Constraint.Compatibility.pullInputs,
  SHIGURE.Transport.Constraint.Compatibility.pullInputs_support,
  SHIGURE.Transport.Constraint.Compatibility.pullInputs_selected,
  SHIGURE.Transport.Constraint.Compatibility.pullInputs_injective,
  SHIGURE.Transport.Constraint.Compatibility.selectedInputs_pull,
  SHIGURE.Transport.Constraint.Compatibility.evaluate_select_map,
  SHIGURE.Transport.Constraint.Compatibility.read_select_comp,
  SHIGURE.Transport.Constraint.Compatibility.evaluate_select_direct,
  SHIGURE.Transport.Constraint.Compatibility.evaluate_select_square,
  SHIGURE.Transport.Constraint.Compatibility.output_select_map,
  SHIGURE.Transport.Constraint.Compatibility.output_select_region,
  SHIGURE.Transport.Constraint.Compatibility.Supported.named_points,
  SHIGURE.Transport.Constraint.Compatibility.Supported.vertex_link,
  SHIGURE.Transport.Constraint.Compatibility.Supported.laws,
  SHIGURE.Transport.Constraint.Compatibility.Supported.written
]

end SHIGURE.AxiomAudit.Part5Compatibility

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Compatibility
