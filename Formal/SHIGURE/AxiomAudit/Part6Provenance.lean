import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationRevision.AffineSearch
import Formal.SHIGURE.Part6.ObservationRevision.Candidates
import Formal.SHIGURE.Part6.ObservationRevision.ConflictSearch
import Formal.SHIGURE.Part6.ObservationRevision.DifferenceAffine
import Formal.SHIGURE.Part6.ObservationRevision.DifferenceCone
import Formal.SHIGURE.Part6.ObservationRevision.DifferenceRecords
import Formal.SHIGURE.Part6.ObservationRevision.DifferenceSupports
import Formal.SHIGURE.Part6.ObservationRevision.MinimalSearch
import Formal.SHIGURE.Part6.ObservationRevision.Provenance
import Formal.SHIGURE.Part6.ObservationRevision.Reverification
import Formal.SHIGURE.Part6.ObservationRevision.Sources
import Formal.SHIGURE.Part6.ObservationRevision.SupportSearch
import Formal.SHIGURE.Part6.ObservationRevision.TableSearch
import Formal.SHIGURE.Part6.ObservationRevision.TotalConflict
import Formal.SHIGURE.Part6.ObservationRevision.TwoRecords
import Formal.SHIGURE.Part6.ObservationRevision.UnexpectedResult
import Formal.SHIGURE.Part6.ObservationRevision.VerificationCosts

/-! # Kernel audit for multiple sources and provenance supports (§19.4–19.5) -/

namespace SHIGURE.AxiomAudit.Part6Provenance

/-- All three absence records together violate totality. -/
theorem check_three :
    ¬ ((Observation.TotalConflict.data 3).join Set.univ).Comp.Nonempty :=
  Observation.TotalConflict.three.2

#shigure_assert_standard_axioms_of [
  SHIGURE.Observation.Sources.affineTest,
  SHIGURE.Observation.Sources.mem_affine_conflicts,
  SHIGURE.Observation.Candidates.supports_iff_affine,
  SHIGURE.Observation.Candidates.affineTest,
  SHIGURE.Observation.Candidates.mem_affine_supports,
  SHIGURE.Observation.Candidates,
  SHIGURE.Observation.Candidates.select,
  SHIGURE.Observation.Candidates.mem_select,
  SHIGURE.Observation.Candidates.adds_trusted,
  SHIGURE.Observation.Candidates.adds,
  SHIGURE.Observation.Candidates.target,
  SHIGURE.Observation.Candidates.target_ne,
  SHIGURE.Observation.Candidates.Supports,
  SHIGURE.Observation.Candidates.supports_iff,
  SHIGURE.Observation.Candidates.bad,
  SHIGURE.Observation.Candidates.disagreement,
  SHIGURE.Observation.Candidates.edges,
  SHIGURE.Observation.Candidates.mem_edges,
  SHIGURE.Observation.Sources.minimal_conflict_iff,
  SHIGURE.Observation.Sources.decideMinimalConflict,
  SHIGURE.Observation.Sources.conflicts,
  SHIGURE.Observation.Sources.mem_conflicts,
  SHIGURE.Observation.DifferenceRecords.lattice,
  SHIGURE.Observation.DifferenceRecords.point,
  SHIGURE.Observation.DifferenceRecords.admits,
  SHIGURE.Observation.DifferenceRecords.encoding,
  SHIGURE.Observation.DifferenceRecords.lastRow,
  SHIGURE.Observation.DifferenceRecords.equation,
  SHIGURE.Observation.DifferenceRecords.test,
  SHIGURE.Observation.DifferenceRecords.labels,
  SHIGURE.Observation.DifferenceRecords.listed,
  SHIGURE.Observation.DifferenceRecords.link,
  SHIGURE.Observation.DifferenceRecords.system,
  SHIGURE.Observation.DifferenceRecords.system_local,
  SHIGURE.Observation.DifferenceRecords.mem_system,
  SHIGURE.Observation.DifferenceRecords.image_eq,
  SHIGURE.Observation.DifferenceRecords.bare,
  SHIGURE.Observation.DifferenceRecords.mem_bare_iff,
  SHIGURE.Observation.DifferenceRecords.bare_image_eq,
  SHIGURE.Observation.DifferenceRecords.delta_eq,
  SHIGURE.Observation.DifferenceRecords.region_eq_univ,
  SHIGURE.Observation.DifferenceRecords.bare_region_eq,
  SHIGURE.Observation.DifferenceRecords.initial_unknown,
  SHIGURE.Observation.DifferenceRecords.lost_dependency,
  SHIGURE.Observation.DifferenceRecords.sig,
  SHIGURE.Observation.DifferenceRecords.frame,
  SHIGURE.Observation.DifferenceRecords.coord,
  SHIGURE.Observation.DifferenceRecords.world,
  SHIGURE.Observation.DifferenceRecords.difference,
  SHIGURE.Observation.DifferenceRecords.data,
  SHIGURE.Observation.DifferenceRecords.reading,
  SHIGURE.Observation.DifferenceRecords.question,
  SHIGURE.Observation.DifferenceRecords.question_iff,
  SHIGURE.Observation.DifferenceRecords.mem_iff,
  SHIGURE.Observation.DifferenceRecords.consistent,
  SHIGURE.Observation.DifferenceRecords.omega_support,
  SHIGURE.Observation.DifferenceRecords.xi_insufficient,
  SHIGURE.Observation.DifferenceRecords.eta_insufficient,
  SHIGURE.Observation.DifferenceRecords.supports_iff,
  SHIGURE.Observation.DifferenceRecords.minimal_iff,
  SHIGURE.Observation.Enumeration.minimals,
  SHIGURE.Observation.Enumeration.mem_minimals,
  SHIGURE.Observation.Enumeration.nodup_minimals,
  SHIGURE.Observation.Enumeration.exists_mem_minimals_subset,
  SHIGURE.Observation.Enumeration.cheapest,
  SHIGURE.Observation.Enumeration.cheapest_some,
  SHIGURE.Observation.Enumeration.cheapest_none_iff,
  SHIGURE.Observation.Candidates.supports_iff_nonempty_hits,
  SHIGURE.Observation.Candidates.supports_iff_hits,
  SHIGURE.Observation.Candidates.minimal_iff_hits,
  SHIGURE.Observation.Candidates.empty_edge_iff,
  SHIGURE.Observation.Candidates.insufficient_iff,
  SHIGURE.Observation.Candidates.stable,
  SHIGURE.Observation.Candidates.formula_iff,
  SHIGURE.Observation.Candidates.revise,
  SHIGURE.Observation.Candidates.mem_revised,
  SHIGURE.Observation.Candidates.retired,
  SHIGURE.Observation.Candidates.mem_revised_select,
  SHIGURE.Observation.Candidates.revision_span,
  SHIGURE.Observation.Candidates.remaining,
  SHIGURE.Observation.Candidates.recompute,
  SHIGURE.Observation.Candidates.recompute_spec,
  SHIGURE.Observation.Item,
  SHIGURE.Observation.Item.Answer,
  SHIGURE.Observation.Item.record,
  SHIGURE.Observation.Item.represents,
  SHIGURE.Observation.Sources,
  SHIGURE.Observation.Sources.entries,
  SHIGURE.Observation.Sources.join,
  SHIGURE.Observation.Sources.single,
  SHIGURE.Observation.Sources.mem_join,
  SHIGURE.Observation.Sources.mem_single,
  SHIGURE.Observation.Sources.adds,
  SHIGURE.Observation.Candidates.Test,
  SHIGURE.Observation.Candidates.testOfDecisions,
  SHIGURE.Observation.Candidates.supports,
  SHIGURE.Observation.Candidates.mem_supports,
  SHIGURE.Observation.Candidates.supports_nodup,
  SHIGURE.Observation.Candidates.optimize,
  SHIGURE.Observation.Candidates.optimize_none_iff,
  SHIGURE.Observation.Candidates.optimize_some,
  SHIGURE.Observation.Sources.tableTest,
  SHIGURE.Observation.Sources.mem_table_conflicts_iff,
  SHIGURE.Observation.Candidates.tableTest,
  SHIGURE.Observation.Candidates.mem_table_supports_iff,
  SHIGURE.Observation.TotalConflict.sig,
  SHIGURE.Observation.TotalConflict.frame,
  SHIGURE.Observation.TotalConflict.data,
  SHIGURE.Observation.TotalConflict.chooseOutput,
  SHIGURE.Observation.TotalConflict.mem_iff,
  SHIGURE.Observation.TotalConflict.conflict_iff,
  SHIGURE.Observation.TotalConflict.minimal,
  SHIGURE.Observation.TotalConflict.three,
  SHIGURE.Observation.TwoRecords.sources,
  SHIGURE.Observation.TwoRecords.plans,
  SHIGURE.Observation.TwoRecords.mem_plans,
  SHIGURE.Observation.TwoRecords.same_completion,
  SHIGURE.Observation.TwoRecords.inconsistent,
  SHIGURE.Observation.TwoRecords.hits_but_invalid,
  SHIGURE.Observation.TwoRecords.finite,
  SHIGURE.Observation.TwoRecords.labels,
  SHIGURE.Observation.TwoRecords.conflicts,
  SHIGURE.Observation.TwoRecords.result,
  SHIGURE.Observation.TwoRecords.question,
  SHIGURE.Observation.TwoRecords.expected,
  SHIGURE.Observation.TwoRecords.updated,
  SHIGURE.Observation.TwoRecords.changed,
  SHIGURE.Observation.TwoRecords.span,
  SHIGURE.Observation.TwoRecords.mem_updated,
  SHIGURE.Observation.TwoRecords.empty_edge,
  SHIGURE.Observation.TwoRecords.rerun,
  SHIGURE.Observation.TwoRecords.results,
  SHIGURE.Observation.DifferenceRecords.direct,
  SHIGURE.Observation.DifferenceRecords.best,
  SHIGURE.Observation.DifferenceRecords.best_spec,
  SHIGURE.Observation.DifferenceRecords.prices,
  SHIGURE.Observation.DifferenceRecords.all_free
]

end SHIGURE.AxiomAudit.Part6Provenance

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6Provenance
