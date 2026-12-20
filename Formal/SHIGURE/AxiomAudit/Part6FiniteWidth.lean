import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Constant
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Cover
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Cycle
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Defect
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Edges
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Forest
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Full
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Path
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Period
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Potential
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.PrimitiveMaps
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Restriction
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Separates
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Small
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Sum
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Supports
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Two
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Vertices
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Width
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.ZeroDegree
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.ZeroMaps

/-! # Kernel audit for the limits of observations of bounded width -/

namespace SHIGURE.AxiomAudit.Part6FiniteWidth

/-- Theorem 20.14. Every finite width misses a change in safety. -/
theorem check_width (k : ℕ) (K : Type) [Field K] :
    ¬ Query.Sufficient (fun closed => (LawSupport.Cycle.system k closed).observation K k)
      (fun closed => (LawSupport.Cycle.system k closed).Safe K) :=
  LawSupport.Cycle.insufficient k K

#shigure_assert_standard_axioms_of [
  SHIGURE.LawSupport.Cycle.constant,
  SHIGURE.LawSupport.Cycle.constant_sufficient,
  SHIGURE.LawSupport.Cycle.constantLabel,
  SHIGURE.LawSupport.Cycle.uniqueLabel,
  SHIGURE.LawSupport.Cycle.constant_set,
  SHIGURE.LawSupport.Cycle.constant_not_width,
  SHIGURE.LawSupport.Cycle.constant_width,
  SHIGURE.LawSupport.Cycle.constant_fine,
  SHIGURE.LawSupport.Cycle.constantEquiv,
  SHIGURE.LawSupport.Cycle.only_empty,
  SHIGURE.LawSupport.Cycle.only_empty_labels,
  SHIGURE.LawSupport.Cycle.separation,
  SHIGURE.LawSupport.Cycle.size,
  SHIGURE.LawSupport.Cycle.two_le,
  SHIGURE.LawSupport.Cycle.lt_size,
  SHIGURE.LawSupport.Cycle.C,
  SHIGURE.LawSupport.Cycle.Source,
  SHIGURE.LawSupport.Cycle.read,
  SHIGURE.LawSupport.Cycle.read_surj,
  SHIGURE.LawSupport.Cycle.card,
  SHIGURE.LawSupport.Cycle.missing,
  SHIGURE.LawSupport.Cycle.next_ne,
  SHIGURE.LawSupport.Cycle.pred_ne,
  SHIGURE.LawSupport.Cycle.size_zero,
  SHIGURE.LawSupport.Cycle.constantMap,
  SHIGURE.LawSupport.Cycle.constantMap_zero,
  SHIGURE.LawSupport.Cycle.constantCoker,
  SHIGURE.LawSupport.Cycle.constant_kernel,
  SHIGURE.LawSupport.Cycle.path_defect,
  SHIGURE.LawSupport.Cycle.cycle_defect,
  SHIGURE.LawSupport.Cycle.vertexV,
  SHIGURE.LawSupport.Cycle.vertexW,
  SHIGURE.LawSupport.Cycle.edgeA,
  SHIGURE.LawSupport.Cycle.edgeB,
  SHIGURE.LawSupport.Cycle.visible_cases,
  SHIGURE.LawSupport.Cycle.vertex_cases,
  SHIGURE.LawSupport.Cycle.d_a,
  SHIGURE.LawSupport.Cycle.d_b,
  SHIGURE.LawSupport.Cycle.path_exact,
  SHIGURE.LawSupport.Cycle.proper_exact,
  SHIGURE.LawSupport.Cycle.path_zero,
  SHIGURE.LawSupport.Cycle.proper_zero,
  SHIGURE.LawSupport.Cycle.path_safe,
  SHIGURE.LawSupport.Cycle.proper_bijective,
  SHIGURE.LawSupport.Cycle.H1,
  SHIGURE.LawSupport.Cycle.cocycle,
  SHIGURE.LawSupport.Cycle.edgeClass,
  SHIGURE.LawSupport.Cycle.class_surjective,
  SHIGURE.LawSupport.Cycle.ker_edgeClass,
  SHIGURE.LawSupport.Cycle.periodEquiv,
  SHIGURE.LawSupport.Cycle.period_class,
  SHIGURE.LawSupport.Cycle.pulse_ne,
  SHIGURE.LawSupport.Cycle.generated,
  SHIGURE.LawSupport.Cycle.not_surjective,
  SHIGURE.LawSupport.Cycle.cycle_unsafe,
  SHIGURE.LawSupport.Cycle.point,
  SHIGURE.LawSupport.Cycle.v,
  SHIGURE.LawSupport.Cycle.w,
  SHIGURE.LawSupport.Cycle.Edge,
  SHIGURE.LawSupport.Cycle.cells,
  SHIGURE.LawSupport.Cycle.a,
  SHIGURE.LawSupport.Cycle.b,
  SHIGURE.LawSupport.Cycle.edge_cases,
  SHIGURE.LawSupport.Cycle.edge_zero,
  SHIGURE.LawSupport.Cycle.tags,
  SHIGURE.LawSupport.Cycle.coarseSupport,
  SHIGURE.LawSupport.Cycle.fineSupport,
  SHIGURE.LawSupport.Cycle.full,
  SHIGURE.LawSupport.Cycle.first,
  SHIGURE.LawSupport.Cycle.second,
  SHIGURE.LawSupport.Cycle.per,
  SHIGURE.LawSupport.Cycle.per_apply,
  SHIGURE.LawSupport.Cycle.per_d0,
  SHIGURE.LawSupport.Cycle.per_zero,
  SHIGURE.LawSupport.Cycle.pulse,
  SHIGURE.LawSupport.Cycle.pulse_first,
  SHIGURE.LawSupport.Cycle.pulse_second,
  SHIGURE.LawSupport.Cycle.per_pulse,
  SHIGURE.LawSupport.Cycle.valueA,
  SHIGURE.LawSupport.Cycle.valueB,
  SHIGURE.LawSupport.Cycle.valueA_eq,
  SHIGURE.LawSupport.Cycle.valueB_eq,
  SHIGURE.LawSupport.Cycle.potential,
  SHIGURE.LawSupport.Cycle.collapse,
  SHIGURE.LawSupport.Cycle.compatible,
  SHIGURE.LawSupport.Cycle.maps,
  SHIGURE.LawSupport.Cycle.system,
  SHIGURE.LawSupport.Cycle.same_data,
  SHIGURE.LawSupport.Cycle.fine,
  SHIGURE.LawSupport.Cycle.coarse,
  SHIGURE.LawSupport.Cycle.coarse_zero,
  SHIGURE.LawSupport.restriction,
  SHIGURE.LawSupport.restriction_refl,
  SHIGURE.LawSupport.restriction_comp,
  SHIGURE.LawSupport.Primitive.u_restriction,
  SHIGURE.LawSupport.Primitive.one_restriction,
  SHIGURE.LawSupport.Cycle.small_zero,
  SHIGURE.LawSupport.Cycle.observationIso,
  SHIGURE.LawSupport.Cycle.observation_eq,
  SHIGURE.LawSupport.Cycle.separates,
  SHIGURE.LawSupport.Cycle.insufficient,
  SHIGURE.LawSupport.Cycle.family_zero,
  SHIGURE.LawSupport.Cycle.coarse_law_zero,
  SHIGURE.LawSupport.Cycle.fine_law_zero,
  SHIGURE.LawSupport.Cycle.lawIso,
  SHIGURE.LawSupport.Bounded,
  SHIGURE.LawSupport.bounded_iff_ncard,
  SHIGURE.LawSupport.Primitive.small,
  SHIGURE.LawSupport.Primitive.observation,
  SHIGURE.LawSupport.Primitive.observation_eq_iff,
  SHIGURE.LawSupport.zeroIso,
  SHIGURE.LawSupport.zeroArrowIso,
  SHIGURE.LawSupport.Cycle.sum_differences,
  SHIGURE.LawSupport.Cycle.primitive_sum,
  SHIGURE.LawSupport.Cycle.tags_v,
  SHIGURE.LawSupport.Cycle.tags_w,
  SHIGURE.LawSupport.Cycle.support_a,
  SHIGURE.LawSupport.Cycle.support_b,
  SHIGURE.LawSupport.Cycle.visible_v,
  SHIGURE.LawSupport.Cycle.visible_w,
  SHIGURE.LawSupport.Cycle.visible_a,
  SHIGURE.LawSupport.Cycle.visible_b,
  SHIGURE.LawSupport.Cycle.pathRead,
  SHIGURE.LawSupport.Cycle.pathRead_injective,
  SHIGURE.LawSupport.Cycle.pathRead_surjective,
  SHIGURE.LawSupport.Cycle.pathZero,
  SHIGURE.LawSupport.Cycle.cycleZero,
  SHIGURE.LawSupport.Cycle.leftSet,
  SHIGURE.LawSupport.Cycle.rightSet,
  SHIGURE.LawSupport.Cycle.disjoint,
  SHIGURE.LawSupport.Cycle.covers,
  SHIGURE.LawSupport.Cycle.left_proper,
  SHIGURE.LawSupport.Cycle.right_proper,
  SHIGURE.LawSupport.Cycle.center,
  SHIGURE.LawSupport.Cycle.previous,
  SHIGURE.LawSupport.Cycle.current,
  SHIGURE.LawSupport.Cycle.left_vertices,
  SHIGURE.LawSupport.Cycle.center_previous,
  SHIGURE.LawSupport.Cycle.left_connected,
  SHIGURE.LawSupport.Width,
  SHIGURE.LawSupport.width_iff_ncard,
  SHIGURE.LawSupport.width_zero_iff,
  SHIGURE.LawSupport.width_zero_iff_empty,
  SHIGURE.LawSupport.width_all,
  SHIGURE.LawSupport.Width.proper,
  SHIGURE.LawSupport.vertexKernel,
  SHIGURE.LawSupport.vertexClass,
  SHIGURE.LawSupport.vertexClass_apply,
  SHIGURE.LawSupport.constantVertex,
  SHIGURE.LawSupport.connectedClass,
  SHIGURE.LawSupport.connectedClass_apply,
  SHIGURE.LawSupport.Primitive.u_constant,
  SHIGURE.LawSupport.Cycle.leftPoint,
  SHIGURE.LawSupport.Cycle.pointZero,
  SHIGURE.LawSupport.Cycle.zero_cycle,
  SHIGURE.LawSupport.Cycle.zero_path,
  SHIGURE.LawSupport.Cycle.zero_differs
]

end SHIGURE.AxiomAudit.Part6FiniteWidth

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6FiniteWidth
