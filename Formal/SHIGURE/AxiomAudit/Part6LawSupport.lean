import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Blocks
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Coarsening
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Comparison
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Decompose
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Diagnostic
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Empty
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Endpoint
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.EndpointExamples
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Examples
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Families
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Fiber
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Moves
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Primitive
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Safe

/-! # Kernel audit for all sufficient Law evaluations and endpoint tests -/

namespace SHIGURE.AxiomAudit.Part6LawSupport

/-- Theorem 20.13 applied to the two extreme outcomes in Example 20.10. -/
theorem check_triangle :
    (Coarsening.Triangle.cycle.primitive (Coarsening.Triangle.merge 2)).Safe ℚ ∧
    ¬ (Coarsening.Triangle.cycle.primitive ⊤).Safe ℚ :=
  ⟨LawSupport.Triangle.pair_safe, LawSupport.Triangle.total_unsafe⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LawSupport.coordinate,
  SHIGURE.LawSupport.coordinates_bijective,
  SHIGURE.LawSupport.coordinate_map,
  SHIGURE.LawSupport.blocks_iff,
  SHIGURE.LawSupport.blocks_isIso_iff,
  SHIGURE.Coarsening.Table.primitive,
  SHIGURE.Coarsening.Table.primitive_u,
  SHIGURE.Coarsening.Table.safe_iff_primitive,
  SHIGURE.Coarsening.Table.safe_iff_laws,
  SHIGURE.LawSupport.Primitive.lawOne_sum,
  SHIGURE.LawSupport.Primitive.lawOne_iff,
  SHIGURE.LawSupport.Primitive.Safe.law,
  SHIGURE.LawSupport.map_sum_zero,
  SHIGURE.LawSupport.map_sum_one,
  SHIGURE.LawSupport.map_sum_two,
  SHIGURE.LawSupport.sumH1,
  SHIGURE.LawSupport.sumH1_coordinate,
  SHIGURE.LawSupport.sumH1_map,
  SHIGURE.LawSupport.Primitive.coarseInput,
  SHIGURE.LawSupport.Primitive.fineInput,
  SHIGURE.LawSupport.Primitive.lawMap,
  SHIGURE.LawSupport.Primitive.lawOne,
  SHIGURE.LawSupport.Primitive.region,
  SHIGURE.LawSupport.Primitive.component,
  SHIGURE.LawSupport.Primitive.fine_visible,
  SHIGURE.LawSupport.Primitive.component_iff,
  SHIGURE.LawSupport.h1_zero_of_exact,
  SHIGURE.LawSupport.h1_no_edges,
  SHIGURE.LawSupport.h1_empty,
  SHIGURE.LawSupport.Primitive.one_empty,
  SHIGURE.LawSupport.Endpoint.changes,
  SHIGURE.LawSupport.Endpoint.mem_changes,
  SHIGURE.LawSupport.Endpoint.kernel_iff,
  SHIGURE.LawSupport.Endpoint.sufficient_iff_kernel,
  SHIGURE.LawSupport.Endpoint.sufficient_iff,
  SHIGURE.LawSupport.Endpoint.observed_iff,
  SHIGURE.LawSupport.Endpoint.hidden,
  SHIGURE.LawSupport.Endpoint.source_injective,
  SHIGURE.LawSupport.Endpoint.kernels,
  SHIGURE.LawSupport.Endpoint.project_injective,
  SHIGURE.LawSupport.Endpoint.recover,
  SHIGURE.LawSupport.Endpoint.identity_sufficient,
  SHIGURE.LawSupport.Endpoint.forget,
  SHIGURE.LawSupport.Endpoint.exchange,
  SHIGURE.LawSupport.Endpoint.exchange_ne,
  SHIGURE.LawSupport.Endpoint.forget_insufficient,
  SHIGURE.LawSupport.Triangle.pair_safe,
  SHIGURE.LawSupport.Triangle.pair_laws,
  SHIGURE.LawSupport.Triangle.total_unsafe,
  SHIGURE.LawSupport.Triangle.total_indicator,
  SHIGURE.LawSupport.projectCycle,
  SHIGURE.LawSupport.projectCycle_val,
  SHIGURE.LawSupport.classes,
  SHIGURE.LawSupport.classes_surjective,
  SHIGURE.LawSupport.class_zero_iff,
  SHIGURE.LawSupport.classes_kernel,
  SHIGURE.LawSupport.h1Equiv,
  SHIGURE.LawSupport.h1Equiv_classOf,
  SHIGURE.LawSupport.sufficient_iff,
  SHIGURE.LawSupport.pulled,
  SHIGURE.LawSupport.pulled_sufficient,
  SHIGURE.LawSupport.pulled_iff,
  SHIGURE.LawSupport.indicator,
  SHIGURE.LawSupport.indicator_sufficient,
  SHIGURE.LawSupport.indicator_true,
  SHIGURE.LawSupport.trueLabel,
  SHIGURE.LawSupport.trueLabel_set,
  SHIGURE.LawSupport.empty_no_true,
  SHIGURE.LawSupport.shortPull,
  SHIGURE.LawSupport.shortPull_map,
  SHIGURE.LawSupport.both_isIso,
  SHIGURE.LawSupport.moved,
  SHIGURE.LawSupport.moveMap,
  SHIGURE.LawSupport.move_safe,
  SHIGURE.LawSupport.route_safe,
  SHIGURE.LawSupport.Primitive,
  SHIGURE.LawSupport.Primitive.fine,
  SHIGURE.LawSupport.Primitive.coarse,
  SHIGURE.LawSupport.Primitive.fine_surj,
  SHIGURE.LawSupport.Primitive.coarse_surj,
  SHIGURE.LawSupport.Primitive.ρ,
  SHIGURE.LawSupport.Primitive.factor,
  SHIGURE.LawSupport.Primitive.left,
  SHIGURE.LawSupport.Primitive.right,
  SHIGURE.LawSupport.Primitive.left_mono,
  SHIGURE.LawSupport.Primitive.right_mono,
  SHIGURE.LawSupport.Primitive.cells,
  SHIGURE.LawSupport.Primitive.compatible,
  SHIGURE.LawSupport.Primitive.maps,
  SHIGURE.LawSupport.Primitive.fineCells,
  SHIGURE.LawSupport.Primitive.coarseCells,
  SHIGURE.LawSupport.Primitive.compareAt,
  SHIGURE.LawSupport.Primitive.u,
  SHIGURE.LawSupport.Primitive.one,
  SHIGURE.LawSupport.Primitive.Safe,
  SHIGURE.LawSupport.Primitive.safe_iff_isIso,
  SHIGURE.LawSupport.Primitive.compareAt_iff,
  SHIGURE.LawSupport.Primitive.safe_of_indicators,
  SHIGURE.LawSupport.Primitive.safe_iff_all,
  SHIGURE.LawSupport.Primitive.safe_iff_finite,
  SHIGURE.LawSupport.Primitive.sources
]

end SHIGURE.AxiomAudit.Part6LawSupport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6LawSupport
