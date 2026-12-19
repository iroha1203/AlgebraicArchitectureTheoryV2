import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.CellComparison
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonExample
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonLabels
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport
import Formal.SHIGURE.Part5.Diagnostics.CellMap
import Formal.SHIGURE.Part5.Diagnostics.CellMapComp
import Formal.SHIGURE.Part5.Diagnostics.CellMapDual
import Formal.SHIGURE.Part5.Diagnostics.CellMapExample
import Formal.SHIGURE.Part5.Diagnostics.CellMapReindex
import Formal.SHIGURE.Part5.Diagnostics.CellMapSupport
import Formal.SHIGURE.Part5.Diagnostics.CellMapVisible
import Formal.SHIGURE.Part5.Diagnostics.CellMapVisibleLaws

/-! # 第16章 §16.1　原始比較とその制限の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5CellMap

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Input.maps_label,
  SHIGURE.Diagnostic.Input.labelMap,
  SHIGURE.Diagnostic.Input.labelMap_eq,
  SHIGURE.Diagnostic.Input.labelMap_compatible,
  SHIGURE.Diagnostic.Input.component,
  SHIGURE.Diagnostic.Input.component_eq,
  SHIGURE.Diagnostic.Input.comparison,
  SHIGURE.Diagnostic.Input.comparison_eq,
  SHIGURE.Diagnostic.Input.shortMap_congr,
  SHIGURE.Diagnostic.Input.comparison_identity,
  SHIGURE.Diagnostic.Input.coarsen_comp,
  SHIGURE.Diagnostic.Input.comparison_thenMap,
  SHIGURE.Diagnostic.CoverExample.projection,
  SHIGURE.Diagnostic.CoverExample.projection_vertex,
  SHIGURE.Diagnostic.CoverExample.projection_edge,
  SHIGURE.Diagnostic.CoverExample.projection_face,
  SHIGURE.Diagnostic.CoverExample.projection_idem,
  SHIGURE.Diagnostic.CoverExample.input_identity,
  SHIGURE.Diagnostic.Input.comparison_f_zero_apply,
  SHIGURE.Diagnostic.Input.comparison_f_one_apply,
  SHIGURE.Diagnostic.Input.comparison_f_two_apply,
  SHIGURE.Diagnostic.Input.comparison_f_one_of_some,
  SHIGURE.Diagnostic.Input.comparison_f_one_of_none,
  SHIGURE.Diagnostic.Input.comparison_f_two_of_some,
  SHIGURE.Diagnostic.Input.comparison_f_two_of_none,
  SHIGURE.Diagnostic.Input.labelsComplex,
  SHIGURE.Diagnostic.Input.restrictLabels,
  SHIGURE.Diagnostic.Input.comparisonLabels,
  SHIGURE.Diagnostic.Input.comparisonLabels_eq,
  SHIGURE.Diagnostic.Input.comparison_restrictLabels,
  SHIGURE.Diagnostic.Input.restrict,
  SHIGURE.Diagnostic.Input.visible_restrict,
  SHIGURE.Diagnostic.Input.restrictSupport,
  SHIGURE.Diagnostic.Input.restrictSupport_eq,
  SHIGURE.Diagnostic.Input.restrictSupport_f_zero_apply,
  SHIGURE.Diagnostic.Input.restrictSupport_f_one_apply,
  SHIGURE.Diagnostic.Input.restrictSupport_f_two_apply,
  SHIGURE.Diagnostic.Input.restrictSupportOfSubset,
  SHIGURE.Diagnostic.Input.restrictSupportOfSubset_eq,
  SHIGURE.Diagnostic.Input.comparison_restrictSupport,
  SHIGURE.Diagnostic.Input.comparison_restrictSupportOfSubset,
  SHIGURE.Diagnostic.CellMap,
  SHIGURE.Diagnostic.CellMap.atom,
  SHIGURE.Diagnostic.CellMap.atom_none,
  SHIGURE.Diagnostic.CellMap.atom_some,
  SHIGURE.Diagnostic.CellMap.Compatible,
  SHIGURE.Diagnostic.CellMap.MapsSupport,
  SHIGURE.Diagnostic.CellMap.identity,
  SHIGURE.Diagnostic.CellMap.thenMap,
  SHIGURE.Diagnostic.CellMap.compatible_identity,
  SHIGURE.Diagnostic.CellMap.maps_identity,
  SHIGURE.Diagnostic.CellMap.map_cancel,
  SHIGURE.Diagnostic.CellMap.cancel_changeRing,
  SHIGURE.Diagnostic.CellMap.cancel_bind,
  SHIGURE.Diagnostic.CellMap.identity_thenMap,
  SHIGURE.Diagnostic.CellMap.thenMap_identity,
  SHIGURE.Diagnostic.CellMap.thenMap_assoc,
  SHIGURE.Diagnostic.CellMap.Compatible.thenMap,
  SHIGURE.Diagnostic.CellMap.MapsSupport.thenMap,
  SHIGURE.Diagnostic.CellMap.push,
  SHIGURE.Diagnostic.CellMap.push_single,
  SHIGURE.Diagnostic.CellMap.push_atom,
  SHIGURE.Diagnostic.CellMap.push_some,
  SHIGURE.Diagnostic.CellMap.push_bind,
  SHIGURE.Diagnostic.CellMap.pull_push_apply,
  SHIGURE.Diagnostic.CellMap.boundary1_push,
  SHIGURE.Diagnostic.CellMap.boundary2_push,
  SHIGURE.Diagnostic.CellMap.shortMap,
  SHIGURE.Diagnostic.CellMap.shortMap_τ₁_apply,
  SHIGURE.Diagnostic.CellMap.shortMap_τ₂_apply,
  SHIGURE.Diagnostic.CellMap.shortMap_τ₃_apply,
  SHIGURE.Diagnostic.CellMap.shortMap_identity,
  SHIGURE.Diagnostic.CellMap.shortMap_thenMap,
  SHIGURE.Diagnostic.CoverExample.maps_input,
  SHIGURE.Diagnostic.CoverExample.fails_support,
  SHIGURE.Diagnostic.CoverExample.eraseFace,
  SHIGURE.Diagnostic.CoverExample.fails_cancel,
  SHIGURE.Diagnostic.CoverExample.collapseAll,
  SHIGURE.Diagnostic.CoverExample.collapse_compatible,
  SHIGURE.Diagnostic.CoverExample.collapse_maps,
  SHIGURE.Diagnostic.CoverExample.family_identity,
  SHIGURE.Diagnostic.Family.reindex,
  SHIGURE.Diagnostic.Family.reindex_f_zero_apply,
  SHIGURE.Diagnostic.Family.reindex_f_one_apply,
  SHIGURE.Diagnostic.Family.reindex_f_two_apply,
  SHIGURE.Diagnostic.Family.reindex_id,
  SHIGURE.Diagnostic.Family.reindex_comp,
  SHIGURE.Diagnostic.Family.restrictLabels,
  SHIGURE.Diagnostic.Family.restrictLabels_f_zero_apply,
  SHIGURE.Diagnostic.Family.restrictLabels_f_one_apply,
  SHIGURE.Diagnostic.Family.restrictLabels_f_two_apply,
  SHIGURE.Diagnostic.Family.map_reindex,
  SHIGURE.Diagnostic.Family.map_restrictLabels,
  SHIGURE.Diagnostic.CellMap.Compatible.maps_edge,
  SHIGURE.Diagnostic.CellMap.Compatible.maps_generated,
  SHIGURE.Diagnostic.CellMap.Compatible.generated_iff,
  SHIGURE.Diagnostic.CellMap.MapsSupport.restrict,
  SHIGURE.Diagnostic.CellMap.visibleMap,
  SHIGURE.Diagnostic.CellMap.visibleMap_v,
  SHIGURE.Diagnostic.CellMap.visibleMap_e,
  SHIGURE.Diagnostic.CellMap.visibleMap_f,
  SHIGURE.Diagnostic.CellMap.visibleMap_e_eq_some_iff,
  SHIGURE.Diagnostic.CellMap.visibleMap_e_eq_none_iff,
  SHIGURE.Diagnostic.CellMap.visibleMap_f_eq_some_iff,
  SHIGURE.Diagnostic.CellMap.visibleMap_f_eq_none_iff,
  SHIGURE.Diagnostic.CellMap.Compatible.visibleMap,
  SHIGURE.Diagnostic.CellMap.visibleMap_identity,
  SHIGURE.Diagnostic.CellMap.visibleMap_thenMap,
  SHIGURE.Diagnostic.CellMap.visibleMap_congr,
  SHIGURE.Diagnostic.CellMap.visibleMap_inclusion,
  SHIGURE.Diagnostic.CellMap.maps_restrict,
  SHIGURE.Diagnostic.CellMap.visibleMap_restrict
]

end SHIGURE.AxiomAudit.Part5CellMap

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5CellMap
