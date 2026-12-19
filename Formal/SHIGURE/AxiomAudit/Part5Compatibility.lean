import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.CompatibilityAction
import Formal.SHIGURE.Part5.Transport.CompatibilityArrow
import Formal.SHIGURE.Part5.Transport.CompatibilityCandidate
import Formal.SHIGURE.Part5.Transport.CompatibilityContext
import Formal.SHIGURE.Part5.Transport.CompatibilityDiagram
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
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedMarks
import Formal.SHIGURE.Part5.Transport.CompatibilityFunctor
import Formal.SHIGURE.Part5.Transport.CompatibilityImage
import Formal.SHIGURE.Part5.Transport.CompatibilityInterface
import Formal.SHIGURE.Part5.Transport.CompatibilityMarks
import Formal.SHIGURE.Part5.Transport.CompatibilityMeaning
import Formal.SHIGURE.Part5.Transport.CompatibilityNarrow
import Formal.SHIGURE.Part5.Transport.CompatibilityProper
import Formal.SHIGURE.Part5.Transport.CompatibilitySelection
import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part5.Transport.CompatibilityTower
import Formal.SHIGURE.Part5.Transport.CompatibilityValueInputs
import Formal.SHIGURE.Part5.Transport.CompatibilityValueMaps
import Formal.SHIGURE.Part5.Transport.CompatibilityValueObservations
import Formal.SHIGURE.Part5.Transport.CompatibilityValuePull
import Formal.SHIGURE.Part5.Transport.CompatibilityValueSquare

/-! # 第14章 §14.5　意味射・固定図式と多項式値の係数変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Compatibility

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Constraint.Compatibility.change_unit,
  SHIGURE.Transport.Constraint.Compatibility.change_comp,
  SHIGURE.Transport.Constraint.Compatibility.fixed_unit,
  SHIGURE.Transport.Constraint.Compatibility.fixed_comp,
  SHIGURE.Transport.Constraint.Compatibility.arrow,
  SHIGURE.Transport.Constraint.Compatibility.edge,
  SHIGURE.Transport.Constraint.Compatibility.candidate,
  SHIGURE.Transport.Constraint.Compatibility.contextual,
  SHIGURE.Transport.Constraint.Compatibility.realize_context,
  SHIGURE.Transport.Constraint.Compatibility.realization,
  SHIGURE.Transport.Constraint.Compatibility.execution,
  SHIGURE.Transport.Constraint.Compatibility.diagrams_eq,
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
  SHIGURE.Transport.Constraint.Compatibility.fixed_map,
  SHIGURE.Transport.Constraint.Compatibility.fixed_map_id,
  SHIGURE.Transport.Constraint.Compatibility.fixed_map_comp,
  SHIGURE.Transport.Constraint.Compatibility.admitted_id,
  SHIGURE.Transport.Constraint.Compatibility.admitted_comp,
  SHIGURE.Transport.Constraint.Compatibility.move_id,
  SHIGURE.Transport.Constraint.Compatibility.move_comp,
  SHIGURE.Transport.Constraint.Compatibility.image,
  SHIGURE.Transport.Constraint.Compatibility.reflect,
  SHIGURE.Transport.Constraint.Compatibility.external_image,
  SHIGURE.Transport.Constraint.Compatibility.admitted_image,
  SHIGURE.Transport.Constraint.Compatibility.component,
  SHIGURE.Transport.Constraint.Compatibility.conjugate,
  SHIGURE.Transport.Constraint.Compatibility.push,
  SHIGURE.Transport.Constraint.Compatibility.push_comp,
  SHIGURE.Transport.Constraint.Compatibility.meaning_unit,
  SHIGURE.Transport.Constraint.Compatibility.meaning_comp,
  SHIGURE.Transport.Constraint.Compatibility.nativeIso,
  SHIGURE.Transport.Constraint.Compatibility.narrow_unit,
  SHIGURE.Transport.Constraint.Compatibility.narrow_comp,
  SHIGURE.Transport.Constraint.Compatibility.Example.actual,
  SHIGURE.Transport.Constraint.Compatibility.Example.kept,
  SHIGURE.Transport.Constraint.Compatibility.Example.excluded,
  SHIGURE.Transport.Constraint.Compatibility.Example.both,
  SHIGURE.Transport.Constraint.Compatibility.selection_unit,
  SHIGURE.Transport.Constraint.Compatibility.selection_comp,
  SHIGURE.Transport.Constraint.Compatibility.strict_iso,
  SHIGURE.Transport.Constraint.Compatibility.paste,
  SHIGURE.Transport.Constraint.Compatibility.right,
  SHIGURE.Transport.Constraint.Compatibility.left,
  SHIGURE.Transport.Constraint.Compatibility.of_app,
  SHIGURE.Transport.Constraint.Compatibility.unique,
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
  SHIGURE.Transport.Constraint.Compatibility.evaluate_select_square,
  SHIGURE.Transport.Constraint.Compatibility.output_select_map,
  SHIGURE.Transport.Constraint.Compatibility.output_select_region
]

end SHIGURE.AxiomAudit.Part5Compatibility

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Compatibility
