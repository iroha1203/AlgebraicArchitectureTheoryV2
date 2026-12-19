import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.OrderedCells
import Formal.SHIGURE.Part5.Diagnostics.OrderedComp
import Formal.SHIGURE.Part5.Diagnostics.OrderedComparison
import Formal.SHIGURE.Part5.Diagnostics.OrderedCompatible
import Formal.SHIGURE.Part5.Diagnostics.OrderedExample
import Formal.SHIGURE.Part5.Diagnostics.OrderedInput
import Formal.SHIGURE.Part5.Diagnostics.OrderedLayers
import Formal.SHIGURE.Part5.Diagnostics.OrderedPair
import Formal.SHIGURE.Part5.Diagnostics.OrderedProjection
import Formal.SHIGURE.Part5.Diagnostics.OrderedReadExample
import Formal.SHIGURE.Part5.Diagnostics.OrderedReading
import Formal.SHIGURE.Part5.Diagnostics.OrderedSort
import Formal.SHIGURE.Part5.Diagnostics.OrderedSupport
import Formal.SHIGURE.Part5.Diagnostics.OrderedThree
import Formal.SHIGURE.Part5.Diagnostics.Triangle
import Formal.SHIGURE.Part5.Diagnostics.TriangleCohomology
import Formal.SHIGURE.Part5.Diagnostics.TrianglePeriod
import Formal.SHIGURE.Part5.Diagnostics.TrianglePrimitive
import Formal.SHIGURE.Part5.Diagnostics.TriangleRank

/-! # 構成16.2a の細分と面なし三角形の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Refinement

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Ordered.Edge,
  SHIGURE.Diagnostic.Ordered.Face,
  SHIGURE.Diagnostic.Ordered.cells,
  SHIGURE.Diagnostic.Ordered.map,
  SHIGURE.Diagnostic.Ordered.map_id,
  SHIGURE.Diagnostic.Ordered.map_comp,
  SHIGURE.Diagnostic.Ordered.map_thenMap_symm,
  SHIGURE.Diagnostic.Ordered.map_symm_thenMap,
  SHIGURE.Diagnostic.Refinement.maps_vertex,
  SHIGURE.Diagnostic.Refinement.maps_support,
  SHIGURE.Diagnostic.Refinement.compare,
  SHIGURE.Diagnostic.Ordered.map_e_eq_some_iff,
  SHIGURE.Diagnostic.Ordered.map_f_eq_some_iff,
  SHIGURE.Diagnostic.Ordered.map_e_eq_none_iff,
  SHIGURE.Diagnostic.Ordered.map_f_eq_none_iff,
  SHIGURE.Diagnostic.Ordered.edges_of_map_f_eq_none,
  SHIGURE.Diagnostic.Ordered.map_compatible,
  SHIGURE.Diagnostic.CoverExample.ascending,
  SHIGURE.Diagnostic.CoverExample.bridge,
  SHIGURE.Diagnostic.CoverExample.bridge_context,
  SHIGURE.Diagnostic.CoverExample.kept,
  SHIGURE.Diagnostic.CoverExample.reversed,
  SHIGURE.Diagnostic.CoverExample.kept_map,
  SHIGURE.Diagnostic.Refinement.diagram,
  SHIGURE.Diagnostic.Refinement.vertices,
  SHIGURE.Diagnostic.Refinement.mem_vertices,
  SHIGURE.Diagnostic.Refinement.input,
  SHIGURE.Diagnostic.Refinement.input_q,
  SHIGURE.Diagnostic.Refinement.input_support,
  SHIGURE.Diagnostic.Refinement.compare_layers,
  SHIGURE.Diagnostic.Refinement.preimage_pair,
  SHIGURE.Diagnostic.Refinement.support_pair,
  SHIGURE.Diagnostic.Refinement.comparePair,
  SHIGURE.Diagnostic.Refinement.comparePair_eq,
  SHIGURE.Diagnostic.Refinement.project,
  SHIGURE.Diagnostic.Refinement.project_val,
  SHIGURE.Diagnostic.Refinement.read_project,
  SHIGURE.Diagnostic.Refinement.project_surjective,
  SHIGURE.Diagnostic.Refinement.project_id,
  SHIGURE.Diagnostic.Refinement.project_comp,
  SHIGURE.Diagnostic.CoverExample.enriched,
  SHIGURE.Diagnostic.CoverExample.enriched_ne,
  SHIGURE.Diagnostic.CoverExample.recovers,
  SHIGURE.Diagnostic.CoverExample.lost_membership,
  SHIGURE.Diagnostic.CoverExample.orderedInput,
  SHIGURE.Diagnostic.CoverExample.enriched_comparison,
  SHIGURE.Diagnostic.Refinement.raw,
  SHIGURE.Diagnostic.Refinement.read,
  SHIGURE.Diagnostic.Refinement.read_val,
  SHIGURE.Diagnostic.Refinement.onto,
  SHIGURE.Diagnostic.Refinement.sufficient,
  SHIGURE.Diagnostic.Refinement.record_eq,
  SHIGURE.Diagnostic.Refinement.readable,
  SHIGURE.Diagnostic.Refinement.bits,
  SHIGURE.Diagnostic.Refinement.bits_iff,
  SHIGURE.Diagnostic.Refinement.preimage_vertex,
  SHIGURE.Diagnostic.Ordered.exists_fine_order,
  SHIGURE.Diagnostic.Ordered.exists_orders,
  SHIGURE.Diagnostic.Ordered.exists_three_orders,
  SHIGURE.Diagnostic.Ordered.exists_orderIso_of_bijective,
  SHIGURE.Diagnostic.Ordered.exists_fine_orderIso,
  SHIGURE.Diagnostic.Refinement.preimage_edge,
  SHIGURE.Diagnostic.Refinement.preimage_face,
  SHIGURE.Diagnostic.Refinement.input_support_eq,
  SHIGURE.Diagnostic.Refinement.compare_eq,
  SHIGURE.Diagnostic.Refinement.compare_id,
  SHIGURE.Diagnostic.Refinement.compare_comp,
  SHIGURE.Diagnostic.Triangle.presentation,
  SHIGURE.Diagnostic.Triangle.model,
  SHIGURE.Diagnostic.Triangle.residual_zero,
  SHIGURE.Diagnostic.Triangle.data,
  SHIGURE.Diagnostic.Triangle.value_zero,
  SHIGURE.Diagnostic.Triangle.cells,
  SHIGURE.Diagnostic.Triangle.input,
  SHIGURE.Diagnostic.Triangle.label,
  SHIGURE.Diagnostic.Triangle.label_eq,
  SHIGURE.Diagnostic.Triangle.vertex,
  SHIGURE.Diagnostic.Triangle.edge,
  SHIGURE.Diagnostic.Triangle.toClass,
  SHIGURE.Diagnostic.Triangle.toClass_apply,
  SHIGURE.Diagnostic.Triangle.toClass_surjective,
  SHIGURE.Diagnostic.Triangle.ker_toClass,
  SHIGURE.Diagnostic.Triangle.periodEquiv,
  SHIGURE.Diagnostic.Triangle.periodEquiv_apply,
  SHIGURE.Diagnostic.Triangle.first_one_ne_zero,
  SHIGURE.Diagnostic.Triangle.Edges,
  SHIGURE.Diagnostic.Triangle.period,
  SHIGURE.Diagnostic.Triangle.period_apply,
  SHIGURE.Diagnostic.Triangle.period_d,
  SHIGURE.Diagnostic.Triangle.closed,
  SHIGURE.Diagnostic.Triangle.first,
  SHIGURE.Diagnostic.Triangle.period_first,
  SHIGURE.Diagnostic.Triangle.class_first_eq_zero_iff,
  SHIGURE.Diagnostic.Triangle.edgeEquiv,
  SHIGURE.Diagnostic.Triangle.edgeEquiv_apply,
  SHIGURE.Diagnostic.Triangle.period_eq_sum,
  SHIGURE.Diagnostic.Triangle.vertexEquiv,
  SHIGURE.Diagnostic.Triangle.vertexEquiv_apply,
  SHIGURE.Diagnostic.Triangle.edgeEquiv_d_apply,
  SHIGURE.Diagnostic.Triangle.primitive,
  SHIGURE.Diagnostic.Triangle.vertexEquiv_primitive,
  SHIGURE.Diagnostic.Triangle.d_primitive,
  SHIGURE.Diagnostic.Triangle.range_d_eq_ker_period,
  SHIGURE.Diagnostic.Triangle.mem_range_d_iff,
  SHIGURE.Diagnostic.Triangle.rangeDEquiv,
  SHIGURE.Diagnostic.Triangle.rangeDEquiv_apply,
  SHIGURE.Diagnostic.Triangle.edgeEquiv_rangeDEquiv_symm_apply,
  SHIGURE.Diagnostic.Triangle.finrank_range_d,
  SHIGURE.Diagnostic.Triangle.finrank_one
]

end SHIGURE.AxiomAudit.Part5Refinement

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Refinement
