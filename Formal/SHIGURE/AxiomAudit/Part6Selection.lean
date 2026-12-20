import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Automorphisms
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Canonical
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Choice
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Encoding
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Examples
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Fixed
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Interval
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Maximal
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Naturality
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Selection
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Triangle
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.TrianglePeriod
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.TriangleRotation

/-! # Kernel audit for equivariant choices of safe coarsenings -/

namespace SHIGURE.AxiomAudit.Part6Selection

/-- Example 20.10. The interval admits a natural choice and the triangle does not. -/
theorem check_selection :
    Coarsening.Interval.segment.Choosable ∧ ¬ Coarsening.Triangle.cycle.Choosable :=
  ⟨Coarsening.Interval.choosable, Coarsening.Triangle.not_choosable⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Coarsening.Table.automorphismEquiv,
  SHIGURE.Coarsening.Table.automorphisms,
  SHIGURE.Coarsening.Table.mem_automorphisms,
  SHIGURE.Coarsening.Table.fixed_iff_automorphisms,
  SHIGURE.Coarsening.Table.movers,
  SHIGURE.Coarsening.Table.mem_movers,
  SHIGURE.Coarsening.Table.movers_nonempty,
  SHIGURE.Coarsening.Table.winner,
  SHIGURE.Coarsening.Table.winner_le,
  SHIGURE.Coarsening.Table.solveCanonical,
  SHIGURE.Coarsening.Table.solveCanonical_success,
  SHIGURE.Coarsening.Table.solveCanonical_failure,
  SHIGURE.Coarsening.Table.solveCanonical_iff,
  SHIGURE.Coarsening.component,
  SHIGURE.Coarsening.transport_independent,
  SHIGURE.Coarsening.sections_iff_fixed,
  SHIGURE.Coarsening.Table.entries,
  SHIGURE.Coarsening.Table.entries_eq,
  SHIGURE.Coarsening.Table.entries_partition,
  SHIGURE.Coarsening.Table.Labels,
  SHIGURE.Coarsening.Table.encode,
  SHIGURE.Coarsening.Table.iso_of_encode_eq,
  SHIGURE.Coarsening.Table.encodings,
  SHIGURE.Coarsening.Table.encodings_nonempty,
  SHIGURE.Coarsening.Table.leastCode,
  SHIGURE.Coarsening.Table.leastCode_realized,
  SHIGURE.Coarsening.Table.leastCode_injective,
  SHIGURE.Coarsening.Triangle.cyclic_sum,
  SHIGURE.Coarsening.Triangle.merge_sum,
  SHIGURE.Coarsening.Triangle.maximalCandidates_eq_image,
  SHIGURE.Coarsening.Triangle.maximalCandidates_card,
  SHIGURE.Coarsening.Triangle.failures_top,
  SHIGURE.Coarsening.Triangle.failures_merge,
  SHIGURE.Coarsening.Triangle.rotation_refutes,
  SHIGURE.Coarsening.Triangle.fixedCandidates_eq_empty,
  SHIGURE.Coarsening.Triangle.solve_eq_refutations,
  SHIGURE.Coarsening.Triangle.solveCanonical_eq_refutations,
  SHIGURE.Coarsening.Interval.fixedCandidates_eq_singleton,
  SHIGURE.Coarsening.Interval.refutations_eq_empty,
  SHIGURE.Coarsening.Interval.select_eq_top,
  SHIGURE.Coarsening.Interval.solve_eq_section,
  SHIGURE.Coarsening.Interval.solveCanonical_eq_top,
  SHIGURE.Coarsening.Separated.components,
  SHIGURE.Coarsening.Partition.bits,
  SHIGURE.Coarsening.Partition.bits_injective,
  SHIGURE.Coarsening.Table.fixedCandidates,
  SHIGURE.Coarsening.Table.mem_fixedCandidates,
  SHIGURE.Coarsening.Table.fixedCandidates_nonempty,
  SHIGURE.Coarsening.Table.canChoose,
  SHIGURE.Coarsening.Table.canChoose_iff,
  SHIGURE.Coarsening.Table.refutations,
  SHIGURE.Coarsening.Table.mem_refutations,
  SHIGURE.Coarsening.Table.refutations_cover,
  SHIGURE.Coarsening.Table.code,
  SHIGURE.Coarsening.Table.code_injective,
  SHIGURE.Coarsening.Table.select,
  SHIGURE.Coarsening.Table.select_some,
  SHIGURE.Coarsening.Table.select_none_iff,
  SHIGURE.Coarsening.Table.select_refutations,
  SHIGURE.Coarsening.Interval.segment,
  SHIGURE.Coarsening.Interval.unique_edge,
  SHIGURE.Coarsening.Interval.exact_cochain,
  SHIGURE.Coarsening.Interval.fine_zero,
  SHIGURE.Coarsening.Interval.top_safe,
  SHIGURE.Coarsening.Interval.maximal_iff,
  SHIGURE.Coarsening.Interval.top_fixed,
  SHIGURE.Coarsening.Interval.choosable,
  SHIGURE.Coarsening.Triangle.classify,
  SHIGURE.Coarsening.Triangle.merge_maximal,
  SHIGURE.Coarsening.Triangle.bot_not_maximal,
  SHIGURE.Coarsening.Triangle.maximal_iff,
  SHIGURE.Coarsening.Triangle.not_fixed,
  SHIGURE.Coarsening.Triangle.not_choosable,
  SHIGURE.Coarsening.Table.maxima,
  SHIGURE.Coarsening.Table.maxima_map,
  SHIGURE.Coarsening.Table.Fixed,
  SHIGURE.Coarsening.Table.Choosable,
  SHIGURE.Coarsening.Table.choosable_iff,
  SHIGURE.Coarsening.Table.Fixed.transport_eq,
  SHIGURE.Coarsening.Table.Fixed.unique_image,
  SHIGURE.Coarsening.Table.Fixed.value,
  SHIGURE.Coarsening.Table.Fixed.value_eq,
  SHIGURE.Coarsening.Table.Fixed.value_maximal,
  SHIGURE.Coarsening.Table.Fixed.value_natural,
  SHIGURE.Coarsening.Table.Fixed.sectionOf,
  SHIGURE.Coarsening.Table.Fixed.sectionOf_base,
  SHIGURE.Coarsening.Table.solve,
  SHIGURE.Coarsening.Table.solve_section,
  SHIGURE.Coarsening.Table.solve_refutations,
  SHIGURE.Coarsening.Table.solve_iff,
  SHIGURE.Coarsening.Triangle.rotation,
  SHIGURE.Coarsening.Triangle.cycle,
  SHIGURE.Coarsening.Triangle.merge,
  SHIGURE.Coarsening.Triangle.directed,
  SHIGURE.Coarsening.Triangle.merge_two,
  SHIGURE.Coarsening.Triangle.opposite_edges,
  SHIGURE.Coarsening.Triangle.fine,
  SHIGURE.Coarsening.Triangle.pair,
  SHIGURE.Coarsening.Triangle.side,
  SHIGURE.Coarsening.Triangle.side_surjective,
  SHIGURE.Coarsening.Triangle.forward,
  SHIGURE.Coarsening.Triangle.backward,
  SHIGURE.Coarsening.Triangle.pair_edges,
  SHIGURE.Coarsening.Triangle.forward_ne_backward,
  SHIGURE.Coarsening.Triangle.pair_vertices,
  SHIGURE.Coarsening.Triangle.side_images,
  SHIGURE.Coarsening.Triangle.sum3,
  SHIGURE.Coarsening.Triangle.sum3_zero,
  SHIGURE.Coarsening.Triangle.finePeriod,
  SHIGURE.Coarsening.Triangle.sum2,
  SHIGURE.Coarsening.Triangle.sum2_zero,
  SHIGURE.Coarsening.Triangle.pairPeriod,
  SHIGURE.Coarsening.Triangle.period_compare,
  SHIGURE.Coarsening.Triangle.merge_two_safe,
  SHIGURE.Coarsening.Triangle.top_not_safe,
  SHIGURE.Coarsening.Triangle.rotate,
  SHIGURE.Coarsening.Triangle.rotate_merge,
  SHIGURE.Coarsening.Triangle.cycle_merges,
  SHIGURE.Coarsening.Triangle.merge_safe,
  SHIGURE.Coarsening.Triangle.mergePeriod,
  SHIGURE.Coarsening.Triangle.merge_period,
  SHIGURE.Coarsening.Triangle.merge_proj,
  SHIGURE.Coarsening.Triangle.merge_graph,
  SHIGURE.Coarsening.Triangle.merge_le_iff,
  SHIGURE.Coarsening.Triangle.merge_injective,
  SHIGURE.Coarsening.Triangle.rotate_moves
]

end SHIGURE.AxiomAudit.Part6Selection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6Selection
