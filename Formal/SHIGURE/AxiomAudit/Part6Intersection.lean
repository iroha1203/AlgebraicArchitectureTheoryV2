import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Biproduct
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Bridge
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Closed
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Connect
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Connecting
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Coordinates
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Diagonal
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Difference
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Generated
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Glue
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Intersection
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Lifts
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Local
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Mayer
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Overlap
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Parts
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Product
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.QSpace
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Regional
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Single
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Union
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Values

/-! # Kernel audit for the class lost in the intersection of support diagrams -/

namespace SHIGURE.AxiomAudit.Part6Intersection

/-- Example 20.15. The intersection contributes a nonzero class. -/
theorem check_delta (k : ℕ) (K : Type) [Field K] :
    LawSupport.Cycle.delta k K (LawSupport.Cycle.z k K) ≠ 0 :=
  LawSupport.Cycle.delta_ne k K

#shigure_assert_standard_axioms_of [
  SHIGURE.LawSupport.biprod_difference,
  SHIGURE.LawSupport.localCoord,
  SHIGURE.LawSupport.local_difference,
  SHIGURE.LawSupport.sameIso_map,
  SHIGURE.LawSupport.Cycle.pointUnion,
  SHIGURE.LawSupport.Cycle.pointUnionIso,
  SHIGURE.LawSupport.Cycle.unionMap,
  SHIGURE.LawSupport.Cycle.unionMap_eq,
  SHIGURE.LawSupport.Cycle.right_visible,
  SHIGURE.LawSupport.Cycle.rightW,
  SHIGURE.LawSupport.Cycle.right_a,
  SHIGURE.LawSupport.Cycle.right_next,
  SHIGURE.LawSupport.Cycle.right_w_constant,
  SHIGURE.LawSupport.Cycle.right_connected,
  SHIGURE.LawSupport.representative,
  SHIGURE.LawSupport.connecting_class,
  SHIGURE.LawSupport.Cycle.delta,
  SHIGURE.LawSupport.Cycle.delta_z,
  SHIGURE.LawSupport.Cycle.unionOne,
  SHIGURE.LawSupport.Cycle.delta_pulse,
  SHIGURE.LawSupport.Cycle.delta_period,
  SHIGURE.LawSupport.Cycle.delta_ne,
  SHIGURE.LawSupport.Cycle.delta_generates,
  SHIGURE.LawSupport.constant_bijective,
  SHIGURE.LawSupport.constantClass,
  SHIGURE.LawSupport.regionCoord,
  SHIGURE.LawSupport.regionCoord_apply,
  SHIGURE.LawSupport.constantClass_map,
  SHIGURE.LawSupport.Cycle.residual,
  SHIGURE.LawSupport.Cycle.residual_value,
  SHIGURE.LawSupport.Cycle.residual_surjective,
  SHIGURE.LawSupport.Cycle.range_diagonal,
  SHIGURE.LawSupport.Cycle.range_residual,
  SHIGURE.LawSupport.Cycle.rCoarse,
  SHIGURE.LawSupport.Cycle.rFine,
  SHIGURE.LawSupport.Cycle.localPoint,
  SHIGURE.LawSupport.Cycle.localPair,
  SHIGURE.LawSupport.Cycle.pointCoord,
  SHIGURE.LawSupport.Cycle.coarse_difference,
  SHIGURE.LawSupport.Cycle.fine_difference,
  SHIGURE.LawSupport.Cycle.rCoarse_surjective,
  SHIGURE.LawSupport.Cycle.unionOne_compare,
  SHIGURE.LawSupport.Cycle.cokerZ,
  SHIGURE.LawSupport.Cycle.cokerZ_one,
  SHIGURE.LawSupport.Cycle.global_generator,
  SHIGURE.LawSupport.Cycle.global_ne,
  SHIGURE.LawSupport.Cycle.global_generated,
  SHIGURE.LawSupport.Cycle.localRow,
  SHIGURE.LawSupport.Cycle.lifted,
  SHIGURE.LawSupport.Cycle.lift_restrict,
  SHIGURE.LawSupport.Cycle.lift_glue,
  SHIGURE.LawSupport.Cycle.meetRead,
  SHIGURE.LawSupport.Cycle.meetRead_injective,
  SHIGURE.LawSupport.Cycle.meetRead_surjective,
  SHIGURE.LawSupport.Cycle.meetCoord,
  SHIGURE.LawSupport.Cycle.meetCoord_class,
  SHIGURE.LawSupport.Cycle.meetCoord_constant,
  SHIGURE.LawSupport.Cycle.first_derivative,
  SHIGURE.LawSupport.Cycle.second_excludes,
  SHIGURE.LawSupport.Cycle.pulse_diagonal,
  SHIGURE.LawSupport.Cycle.coarse_region_zero,
  SHIGURE.LawSupport.Cycle.fine_region_zero,
  SHIGURE.LawSupport.Cycle.coarse_meet_zero,
  SHIGURE.LawSupport.Cycle.fine_meet_zero,
  SHIGURE.LawSupport.Cycle.regionalOne,
  SHIGURE.LawSupport.Cycle.regional_bijective,
  SHIGURE.LawSupport.Cycle.left_bijective,
  SHIGURE.LawSupport.Cycle.right_bijective,
  SHIGURE.LawSupport.Cycle.Z,
  SHIGURE.LawSupport.Cycle.lost_zero,
  SHIGURE.LawSupport.Cycle.globalCoker,
  SHIGURE.LawSupport.Cycle.enterCoker,
  SHIGURE.LawSupport.Cycle.enterCoker_bijective,
  SHIGURE.LawSupport.Cycle.globalEquiv,
  SHIGURE.LawSupport.Cycle.globalEquiv_mk,
  SHIGURE.LawSupport.Cycle.seen_both,
  SHIGURE.LawSupport.Cycle.meet_vertex,
  SHIGURE.LawSupport.Cycle.meet_no_edges,
  SHIGURE.LawSupport.Cycle.firstVertex,
  SHIGURE.LawSupport.Cycle.secondVertex,
  SHIGURE.LawSupport.Cycle.first_ne_second,
  SHIGURE.LawSupport.Cycle.meet_vertices,
  SHIGURE.LawSupport.Cycle.meetPoint,
  SHIGURE.LawSupport.Cycle.meet_unique,
  SHIGURE.LawSupport.Cycle.left_constants,
  SHIGURE.LawSupport.Cycle.right_constants,
  SHIGURE.LawSupport.Cycle.point_constants,
  SHIGURE.LawSupport.Cycle.point_left,
  SHIGURE.LawSupport.Cycle.point_right,
  SHIGURE.LawSupport.Cycle.point_meet,
  SHIGURE.LawSupport.prod_d,
  SHIGURE.LawSupport.prod_d_first,
  SHIGURE.LawSupport.Cycle.coarseQ,
  SHIGURE.LawSupport.Cycle.fineQ,
  SHIGURE.LawSupport.Cycle.coarseQ_zero,
  SHIGURE.LawSupport.Cycle.fineQEquiv,
  SHIGURE.LawSupport.Cycle.fineQEquiv_mk,
  SHIGURE.LawSupport.Cycle.q,
  SHIGURE.LawSupport.Cycle.q_zero,
  SHIGURE.LawSupport.Cycle.cokerQEquiv,
  SHIGURE.LawSupport.Cycle.fineArea,
  SHIGURE.LawSupport.Cycle.coarseArea,
  SHIGURE.LawSupport.Cycle.maps_values,
  SHIGURE.LawSupport.Cycle.leftFiber,
  SHIGURE.LawSupport.Cycle.rightFiber,
  SHIGURE.LawSupport.Cycle.fiber_covers,
  SHIGURE.LawSupport.Cycle.fineMeet,
  SHIGURE.LawSupport.Cycle.coarseMeet,
  SHIGURE.LawSupport.Cycle.fine_part,
  SHIGURE.LawSupport.Cycle.coarse_part,
  SHIGURE.LawSupport.singleClosed,
  SHIGURE.LawSupport.singleClosed_value,
  SHIGURE.LawSupport.singleClass,
  SHIGURE.LawSupport.singleClass_apply,
  SHIGURE.LawSupport.single_zero,
  SHIGURE.LawSupport.whole_area,
  SHIGURE.LawSupport.sameIso,
  SHIGURE.LawSupport.sameIso_edge,
  SHIGURE.LawSupport.Cycle.union_eq,
  SHIGURE.LawSupport.Cycle.unionIso,
  SHIGURE.LawSupport.Cycle.unionIso_edge,
  SHIGURE.LawSupport.Cycle.leftArea,
  SHIGURE.LawSupport.Cycle.rightArea,
  SHIGURE.LawSupport.Cycle.unionArea,
  SHIGURE.LawSupport.Cycle.spike,
  SHIGURE.LawSupport.Cycle.spike_values,
  SHIGURE.LawSupport.Cycle.zeta,
  SHIGURE.LawSupport.Cycle.z,
  SHIGURE.LawSupport.Cycle.z_coord,
  SHIGURE.LawSupport.Cycle.sideX,
  SHIGURE.LawSupport.Cycle.unionPulse,
  SHIGURE.LawSupport.Cycle.unionPulse_value,
  SHIGURE.LawSupport.Cycle.unionCycle
]

end SHIGURE.AxiomAudit.Part6Intersection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6Intersection
