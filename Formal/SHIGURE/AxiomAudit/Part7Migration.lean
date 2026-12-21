import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.ChangePathsCosts.NamedConnectionConsequences
import Formal.SHIGURE.Part7.ChangePathsCosts.NamedConnectionMigration
import Formal.SHIGURE.Part7.ChangePathsCosts.NamedConnectionSearch

/-! # Kernel audit for temporary connection resources and required width (Appendix E.3–E.4 and E.7) -/

namespace SHIGURE.AxiomAudit.Part7Migration

open NamedConnectionMigration

/-- One connection on the path of two vertices saves a whole unit of width. -/
theorem check_width :
    requiredWidth (⊤ : SimpleGraph Bool) 0 = 2 ∧
      requiredWidth (⊤ : SimpleGraph Bool) 1 = 1 :=
  two_vertex_requiredWidth

#shigure_assert_standard_axioms_of [
  SHIGURE.NamedConnectionMigration.cutObject,
  SHIGURE.NamedConnectionMigration.cutInitial,
  SHIGURE.NamedConnectionMigration.isInitial_iff_eq_cut,
  SHIGURE.NamedConnectionMigration.path_law_empty_iff,
  SHIGURE.NamedConnectionMigration.path_no_connection_impossible,
  SHIGURE.NamedConnectionMigration.two_vertex_minPeak,
  SHIGURE.NamedConnectionMigration.two_vertex_requiredWidth,
  SHIGURE.NamedConnectionMigration.State,
  SHIGURE.NamedConnectionMigration.Move,
  SHIGURE.NamedConnectionMigration.start,
  SHIGURE.NamedConnectionMigration.finish,
  SHIGURE.NamedConnectionMigration.resource,
  SHIGURE.NamedConnectionMigration.width,
  SHIGURE.NamedConnectionMigration.bit,
  SHIGURE.NamedConnectionMigration.Law,
  SHIGURE.NamedConnectionMigration.advance,
  SHIGURE.NamedConnectionMigration.Step,
  SHIGURE.NamedConnectionMigration.Run,
  SHIGURE.NamedConnectionMigration.Partition,
  SHIGURE.NamedConnectionMigration.two_vertex_law,
  SHIGURE.NamedConnectionMigration.two_vertex_step,
  SHIGURE.NamedConnectionMigration.two_vertex_run,
  SHIGURE.NamedConnectionMigration.two_vertex_partition,
  SHIGURE.NamedConnectionMigration.bit_eq_true,
  SHIGURE.NamedConnectionMigration.bit_eq_false,
  SHIGURE.NamedConnectionMigration.bitEquiv,
  SHIGURE.NamedConnectionMigration.stateEquiv,
  SHIGURE.NamedConnectionMigration.step_iff,
  SHIGURE.NamedConnectionMigration.run_nil_iff,
  SHIGURE.NamedConnectionMigration.run_cons_iff,
  SHIGURE.NamedConnectionMigration.bit_law_iff_polynomial,
  SHIGURE.NamedConnectionMigration.law_iff_polynomial,
  SHIGURE.NamedConnectionMigration.cut,
  SHIGURE.NamedConnectionMigration.mem_cut_iff,
  SHIGURE.NamedConnectionMigration.law_iff_cut_subset,
  SHIGURE.NamedConnectionMigration.isLeast_cut,
  SHIGURE.NamedConnectionMigration.isLeast_iff_eq_cut,
  SHIGURE.NamedConnectionMigration.cut_empty,
  SHIGURE.NamedConnectionMigration.cut_univ,
  SHIGURE.NamedConnectionMigration.phaseAt,
  SHIGURE.NamedConnectionMigration.stateAt,
  SHIGURE.NamedConnectionMigration.stateAt_fst,
  SHIGURE.NamedConnectionMigration.Run.law_stateAt,
  SHIGURE.NamedConnectionMigration.Run.partition,
  SHIGURE.NamedConnectionMigration.peak,
  SHIGURE.NamedConnectionMigration.cutPeak,
  SHIGURE.NamedConnectionMigration.install,
  SHIGURE.NamedConnectionMigration.install_blocks,
  SHIGURE.NamedConnectionMigration.stateAt_install,
  SHIGURE.NamedConnectionMigration.Partition.run_install,
  SHIGURE.NamedConnectionMigration.run_install,
  SHIGURE.NamedConnectionMigration.Run.cut_subset,
  SHIGURE.NamedConnectionMigration.isLeast_connections,
  SHIGURE.NamedConnectionMigration.Run.cutPeak_le_peak,
  SHIGURE.NamedConnectionMigration.peak_install,
  SHIGURE.NamedConnectionMigration.partition_iff,
  SHIGURE.NamedConnectionMigration.Partition.length_le,
  SHIGURE.NamedConnectionMigration.foldl_singletons,
  SHIGURE.NamedConnectionMigration.singleton_partition_iff,
  SHIGURE.NamedConnectionMigration.partition_one_iff,
  SHIGURE.NamedConnectionMigration.enumerate,
  SHIGURE.NamedConnectionMigration.mem_enumerate_iff,
  SHIGURE.NamedConnectionMigration.mem_full_enumeration_iff,
  SHIGURE.NamedConnectionMigration.enumeration_nonempty,
  SHIGURE.NamedConnectionMigration.minPeak,
  SHIGURE.NamedConnectionMigration.isLeast_cutPeak,
  SHIGURE.NamedConnectionMigration.Run.minPeak_le,
  SHIGURE.NamedConnectionMigration.optimalRuns,
  SHIGURE.NamedConnectionMigration.mem_optimalRuns_iff,
  SHIGURE.NamedConnectionMigration.optimalRuns_nonempty,
  SHIGURE.NamedConnectionMigration.isLeast_peak,
  SHIGURE.NamedConnectionMigration.minPeak_empty,
  SHIGURE.NamedConnectionMigration.orderPeak,
  SHIGURE.NamedConnectionMigration.cutPeak_singletons,
  SHIGURE.NamedConnectionMigration.minPeak_one_is_cutwidth,
  SHIGURE.NamedConnectionMigration.bit_eq_of_reachable,
  SHIGURE.NamedConnectionMigration.law_empty_iff,
  SHIGURE.NamedConnectionMigration.stateAt_empty_iff,
  SHIGURE.NamedConnectionMigration.peak_zero_iff,
  SHIGURE.NamedConnectionMigration.not_run_nil,
  SHIGURE.NamedConnectionMigration.Run.width_pos,
  SHIGURE.NamedConnectionMigration.Run.card_le_width_of_peak_zero,
  SHIGURE.NamedConnectionMigration.no_connection_impossible,
  SHIGURE.NamedConnectionMigration.Run.mono,
  SHIGURE.NamedConnectionMigration.simultaneous_run,
  SHIGURE.NamedConnectionMigration.minPeak_le_iff,
  SHIGURE.NamedConnectionMigration.feasibleWidths,
  SHIGURE.NamedConnectionMigration.mem_feasibleWidths_iff,
  SHIGURE.NamedConnectionMigration.feasibleWidths_nonempty,
  SHIGURE.NamedConnectionMigration.requiredWidth,
  SHIGURE.NamedConnectionMigration.isLeast_feasibleWidth,
  SHIGURE.NamedConnectionMigration.isLeast_runWidth,
  SHIGURE.NamedConnectionMigration.requiredWidth_le_iff
]

end SHIGURE.AxiomAudit.Part7Migration

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Migration
