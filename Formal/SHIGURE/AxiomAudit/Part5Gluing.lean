import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Operations.Cover
import Formal.SHIGURE.Part5.Operations.CoverChart
import Formal.SHIGURE.Part5.Operations.CoverChartEquiv
import Formal.SHIGURE.Part5.Operations.CoverCoeff
import Formal.SHIGURE.Part5.Operations.CoverConstant
import Formal.SHIGURE.Part5.Operations.CoverDelta
import Formal.SHIGURE.Part5.Operations.CoverDifference
import Formal.SHIGURE.Part5.Operations.CoverEdge
import Formal.SHIGURE.Part5.Operations.CoverEdgeEquiv
import Formal.SHIGURE.Part5.Operations.CoverGlobal
import Formal.SHIGURE.Part5.Operations.CoverGlue
import Formal.SHIGURE.Part5.Operations.CoverGlueTest
import Formal.SHIGURE.Part5.Operations.CoverLifts
import Formal.SHIGURE.Part5.Operations.CoverMatching
import Formal.SHIGURE.Part5.Operations.CoverPairs
import Formal.SHIGURE.Part5.Operations.CoverRegion
import Formal.SHIGURE.Part5.Operations.CoverRestrict
import Formal.SHIGURE.Part5.Operations.CoverRestrictGlobal
import Formal.SHIGURE.Part5.Operations.CoverSheaf
import Formal.SHIGURE.Part5.Operations.CoverSheafTest
import Formal.SHIGURE.Part5.Operations.CoverSign
import Formal.SHIGURE.Part5.Operations.CoverSpecified
import Formal.SHIGURE.Part5.Operations.CoverTest
import Formal.SHIGURE.Part5.Operations.CoverTopology
import Formal.SHIGURE.Part5.Operations.CoverTrivial
import Formal.SHIGURE.Part5.Operations.CoverTwist

/-! # 構成16.12 の状態の層と定理12.5 の指定障害の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Gluing

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Operation.star,
  SHIGURE.Diagnostic.Operation.vertex_mem,
  SHIGURE.Diagnostic.Operation.edge_mem,
  SHIGURE.Diagnostic.Operation.star_nonempty,
  SHIGURE.Diagnostic.Operation.star_cover,
  SHIGURE.Diagnostic.Operation.star_common,
  SHIGURE.Diagnostic.Operation.star_inter,
  SHIGURE.Diagnostic.Operation.regionOpen,
  SHIGURE.Diagnostic.Operation.mem_regionOpen,
  SHIGURE.Diagnostic.Operation.offset,
  SHIGURE.Diagnostic.Operation.offset_vertex,
  SHIGURE.Diagnostic.Operation.offset_source,
  SHIGURE.Diagnostic.Operation.offset_other,
  SHIGURE.Diagnostic.Operation.offset_target,
  SHIGURE.Diagnostic.Operation.ofValue,
  SHIGURE.Diagnostic.Operation.ofValue_apply,
  SHIGURE.Diagnostic.Operation.ofValue_injective,
  SHIGURE.Diagnostic.Operation.ofValue_surjective,
  SHIGURE.Diagnostic.Operation.chart,
  SHIGURE.Diagnostic.Operation.chart_apply,
  SHIGURE.Diagnostic.Operation.starCoeff,
  SHIGURE.Diagnostic.Operation.starCoeff_res,
  SHIGURE.Diagnostic.Operation.starCoeff_empty,
  SHIGURE.Diagnostic.Operation.vertex_nonempty,
  SHIGURE.Diagnostic.Operation.vertexEquiv,
  SHIGURE.Diagnostic.Operation.vertexEquiv_apply,
  SHIGURE.Diagnostic.Operation.vertexEquiv_symm_apply,
  SHIGURE.Diagnostic.Operation.isOpen_in_starSpace_iff,
  SHIGURE.Diagnostic.Operation.stateLaw_zero_iff,
  SHIGURE.Diagnostic.Operation.constantEquiv,
  SHIGURE.Diagnostic.Operation.constantEquiv_apply,
  SHIGURE.Diagnostic.Operation.constantEquiv_res,
  SHIGURE.Diagnostic.Operation.delta_vertex_apply,
  SHIGURE.Diagnostic.Operation.delta_vertex,
  SHIGURE.Diagnostic.Operation.high_subsingleton,
  SHIGURE.Diagnostic.Operation.delta_one_eq_zero,
  SHIGURE.Diagnostic.Operation.difference_at,
  SHIGURE.Diagnostic.Operation.difference_eq_negative,
  SHIGURE.Diagnostic.Operation.onPairs,
  SHIGURE.Diagnostic.Operation.onPairs_apply,
  SHIGURE.Diagnostic.Operation.onPairs_eq_iff,
  SHIGURE.Diagnostic.Operation.onPairs_add,
  SHIGURE.Diagnostic.Operation.onPairs_bijective,
  SHIGURE.Diagnostic.Operation.edgesEquiv,
  SHIGURE.Diagnostic.Operation.edgesEquiv_apply,
  SHIGURE.Diagnostic.Operation.globalEquiv,
  SHIGURE.Diagnostic.Operation.globalEquiv_apply,
  SHIGURE.Diagnostic.Operation.globalEquiv_symm_apply,
  SHIGURE.Diagnostic.Operation.globalEquiv_symm_edge,
  SHIGURE.Diagnostic.Operation.obstruction_zero_iff_global,
  SHIGURE.Diagnostic.Operation.execute_global,
  SHIGURE.Diagnostic.Operation.Circuit.specified_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.no_matches_pulse,
  SHIGURE.Diagnostic.Operation.Circuit.specified_balanced,
  SHIGURE.Diagnostic.Operation.Circuit.matches_balanced,
  SHIGURE.Diagnostic.Operation.Circuit.balanced_global,
  SHIGURE.Diagnostic.Operation.affineRes_add,
  SHIGURE.Diagnostic.Operation.starLifts,
  SHIGURE.Diagnostic.Operation.starLifts_restrict,
  SHIGURE.Diagnostic.Operation.matches_iff_transition,
  SHIGURE.Diagnostic.Operation.matching_bijective,
  SHIGURE.Diagnostic.Operation.specified_zero_iff_global,
  SHIGURE.Diagnostic.Operation.overlap_pair,
  SHIGURE.Diagnostic.Operation.pair_ext,
  SHIGURE.Diagnostic.Operation.pair_has_edge,
  SHIGURE.Diagnostic.Operation.overlap_high,
  SHIGURE.Diagnostic.Operation.star_region_eq_of_vertex_mem,
  SHIGURE.Diagnostic.Operation.star_region_cases,
  SHIGURE.Diagnostic.Operation.star_region_eq_or_eq,
  SHIGURE.Diagnostic.Operation.localRes,
  SHIGURE.Diagnostic.Operation.localRes_apply,
  SHIGURE.Diagnostic.Operation.affineRes,
  SHIGURE.Diagnostic.Operation.chart_affineRes,
  SHIGURE.Diagnostic.Operation.affineRes_apply,
  SHIGURE.Diagnostic.Operation.affineRes_id,
  SHIGURE.Diagnostic.Operation.affineRes_comp,
  SHIGURE.Diagnostic.Operation.globalRes,
  SHIGURE.Diagnostic.Operation.chart_globalRes,
  SHIGURE.Diagnostic.Operation.globalRes_nat,
  SHIGURE.Diagnostic.Operation.globalRes_choices,
  SHIGURE.Diagnostic.Operation.starSpace,
  SHIGURE.Diagnostic.Operation.incident_mem,
  SHIGURE.Diagnostic.Operation.stateLaw,
  SHIGURE.Diagnostic.Operation.stateSheaf,
  SHIGURE.Diagnostic.Operation.States,
  SHIGURE.Diagnostic.Operation.stateAt,
  SHIGURE.Diagnostic.Operation.stateLaw_iff,
  SHIGURE.Diagnostic.Operation.states_ext,
  SHIGURE.Diagnostic.Operation.stateAt_res,
  SHIGURE.Diagnostic.Operation.stateAt_law,
  SHIGURE.Diagnostic.Operation.Circuit.zero_global,
  SHIGURE.Diagnostic.Operation.Circuit.no_pulse_global,
  SHIGURE.Diagnostic.Operation.delta_vertex_neg,
  SHIGURE.Diagnostic.Operation.signedClass,
  SHIGURE.Diagnostic.Operation.signedClass_apply,
  SHIGURE.Diagnostic.Operation.signedClass_surjective,
  SHIGURE.Diagnostic.Operation.toEdgeClass_zero_iff_signedClass,
  SHIGURE.Diagnostic.Operation.signEquiv,
  SHIGURE.Diagnostic.Operation.signEquiv_apply,
  SHIGURE.Diagnostic.Operation.mismatch_difference,
  SHIGURE.Diagnostic.Operation.signEquiv_obstruction,
  SHIGURE.Diagnostic.Operation.triangle_inter,
  SHIGURE.Diagnostic.Operation.loop_inter,
  SHIGURE.Diagnostic.Operation.starTopology,
  SHIGURE.Diagnostic.Operation.isOpen_starTopology_iff,
  SHIGURE.Diagnostic.Operation.isOpen_star,
  SHIGURE.Diagnostic.Operation.isConnected_star,
  SHIGURE.Diagnostic.Operation.adj_iff_star_inter,
  SHIGURE.Diagnostic.Operation.isConnected_star_inter,
  SHIGURE.Diagnostic.Operation.star_triple_eq_empty,
  SHIGURE.Diagnostic.Operation.localChart,
  SHIGURE.Diagnostic.Operation.localChart_apply,
  SHIGURE.Diagnostic.Operation.localChart_res,
  SHIGURE.Diagnostic.Operation.localChart_transition,
  SHIGURE.Diagnostic.Operation.untwist,
  SHIGURE.Diagnostic.Operation.untwist_apply,
  SHIGURE.Diagnostic.Operation.untwist_symm_apply,
  SHIGURE.Diagnostic.Operation.untwist_res,
  SHIGURE.Diagnostic.Operation.untwist_symm_res
]

end SHIGURE.AxiomAudit.Part5Gluing

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Gluing
