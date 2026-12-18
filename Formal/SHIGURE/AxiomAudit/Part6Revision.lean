import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationRevision.AdditionExample
import Formal.SHIGURE.Part6.ObservationRevision.DefiniteAddition
import Formal.SHIGURE.Part6.ObservationRevision.Endpoints
import Formal.SHIGURE.Part6.ObservationRevision.FiniteCone
import Formal.SHIGURE.Part6.ObservationRevision.FiniteRevision
import Formal.SHIGURE.Part6.ObservationRevision.InvalidationCone
import Formal.SHIGURE.Part6.ObservationRevision.LinkedConflict
import Formal.SHIGURE.Part6.ObservationRevision.LinkedImpact
import Formal.SHIGURE.Part6.ObservationRevision.LinkedInvariance
import Formal.SHIGURE.Part6.ObservationRevision.LinkedRecords
import Formal.SHIGURE.Part6.ObservationRevision.LocalInvariance
import Formal.SHIGURE.Part6.ObservationRevision.PrimitiveSupports
import Formal.SHIGURE.Part6.ObservationRevision.ProductDecomposition
import Formal.SHIGURE.Part6.ObservationRevision.ReferenceExamples
import Formal.SHIGURE.Part6.ObservationRevision.Revision

/-! # Kernel audit for additions and local effects of revisions (§19.1–19.2) -/

namespace SHIGURE.AxiomAudit.Part6Revision

/-- The independent slot has the same possibilities after replacement. -/
theorem check_replacement :
    Observation.LinkedRecords.readZ '' (Observation.LinkedRecords.side 0).Comp =
    Observation.LinkedRecords.readZ '' (Observation.LinkedRecords.side 1).Comp :=
  Observation.LinkedRecords.off_cone

#shigure_assert_standard_axioms_of [
  SHIGURE.Observation.LawExample.confirmed,
  SHIGURE.Observation.LawExample.adds_confirmed,
  SHIGURE.Observation.LawExample.confirmed_nonempty,
  SHIGURE.Observation.LawExample.confirmed_zero,
  SHIGURE.Observation.LawExample.resolved_application,
  SHIGURE.Observation.LawExample.resolved_conclusion,
  SHIGURE.Observation.value_of_subset,
  SHIGURE.Observation.Presentation.Adds.formula_value,
  SHIGURE.Observation.Presentation.Adds.output_range,
  SHIGURE.Observation.Presentation.Adds.applicability_eq,
  SHIGURE.Observation.Presentation.Adds.conclusionValue_eq,
  SHIGURE.Observation.Revision.Endpoint,
  SHIGURE.Observation.Revision.Endpoint.Local,
  SHIGURE.Observation.Revision.Endpoint.local_iff,
  SHIGURE.Observation.Revision.Endpoint.solutions,
  SHIGURE.Observation.Revision.Endpoint.mem_solutions,
  SHIGURE.Observation.Revision.Endpoint.edges,
  SHIGURE.Observation.Revision.Endpoint.support_mem,
  SHIGURE.Observation.Revision.Endpoint.delta,
  SHIGURE.Observation.Revision.Endpoint.mem_delta,
  SHIGURE.Observation.Revision.Endpoint.region,
  SHIGURE.Observation.Revision.Endpoint.delta_subset,
  SHIGURE.Observation.Revision.Endpoint.split,
  SHIGURE.Observation.Revision.Endpoint.region_least,
  SHIGURE.Observation.Revision.Endpoint.common,
  SHIGURE.Observation.Revision.Endpoint.specified_eq,
  SHIGURE.Observation.Revision.finiteEdges,
  SHIGURE.Observation.Revision.mem_finiteEdges,
  SHIGURE.Observation.Revision.coneStep,
  SHIGURE.Observation.Revision.mem_coneStep,
  SHIGURE.Observation.Revision.subset_coneStep,
  SHIGURE.Observation.Revision.coneStep_subset_of_closed,
  SHIGURE.Observation.Revision.coneStep_eq_iff,
  SHIGURE.Observation.Revision.iterate_coneStep_bounds,
  SHIGURE.Observation.Revision.finiteCone,
  SHIGURE.Observation.Revision.coneStep_iterate_eq_of_card_le,
  SHIGURE.Observation.Revision.coneStep_finiteCone,
  SHIGURE.Observation.Revision.exists_coneStep_stabilization,
  SHIGURE.Observation.Revision.coe_finiteCone,
  SHIGURE.Observation.Revision.Endpoint.seed,
  SHIGURE.Observation.Revision.Endpoint.coe_seed,
  SHIGURE.Observation.Revision.Endpoint.compute,
  SHIGURE.Observation.Revision.Endpoint.compute_eq,
  SHIGURE.Observation.Revision.Constraint,
  SHIGURE.Observation.Revision.Closed,
  SHIGURE.Observation.Revision.closed_iff,
  SHIGURE.Observation.Revision.closed_sInter,
  SHIGURE.Observation.Revision.cone,
  SHIGURE.Observation.Revision.subset_cone,
  SHIGURE.Observation.Revision.cone_closed,
  SHIGURE.Observation.Revision.cone_least,
  SHIGURE.Observation.LinkedRecords.extra,
  SHIGURE.Observation.LinkedRecords.conflict,
  SHIGURE.Observation.LinkedRecords.conflict_local,
  SHIGURE.Observation.LinkedRecords.conflict_image,
  SHIGURE.Observation.LinkedRecords.conflict_outside,
  SHIGURE.Observation.LinkedRecords.conflict_projection,
  SHIGURE.Observation.LinkedRecords.delta_eq,
  SHIGURE.Observation.LinkedRecords.edges_eq,
  SHIGURE.Observation.LinkedRecords.region_eq,
  SHIGURE.Observation.LinkedRecords.both,
  SHIGURE.Observation.LinkedRecords.adds_both,
  SHIGURE.Observation.LinkedRecords.not_span,
  SHIGURE.Observation.LinkedRecords.both_empty,
  SHIGURE.Observation.LinkedRecords.readZ,
  SHIGURE.Observation.LinkedRecords.independent_image,
  SHIGURE.Observation.LinkedRecords.projection_lost,
  SHIGURE.Observation.LinkedRecords.computed,
  SHIGURE.Observation.LinkedRecords.closure_checks,
  SHIGURE.Observation.LinkedRecords.off_cone,
  SHIGURE.Observation.LinkedRecords.insufficient,
  SHIGURE.Observation.LinkedRecords.not_local,
  SHIGURE.Observation.LinkedRecords.sig,
  SHIGURE.Observation.LinkedRecords.frame,
  SHIGURE.Observation.LinkedRecords.record,
  SHIGURE.Observation.LinkedRecords.retained,
  SHIGURE.Observation.LinkedRecords.side,
  SHIGURE.Observation.LinkedRecords.span,
  SHIGURE.Observation.LinkedRecords.record_iff,
  SHIGURE.Observation.LinkedRecords.mem_side,
  SHIGURE.Observation.LinkedRecords.link,
  SHIGURE.Observation.LinkedRecords.link_local,
  SHIGURE.Observation.LinkedRecords.system,
  SHIGURE.Observation.LinkedRecords.system_local,
  SHIGURE.Observation.LinkedRecords.mem_system,
  SHIGURE.Observation.LinkedRecords.world,
  SHIGURE.Observation.LinkedRecords.image_eq,
  SHIGURE.Observation.LinkedRecords.realizes,
  SHIGURE.Observation.LinkedRecords.not_adds,
  SHIGURE.Observation.LinkedRecords.flip,
  SHIGURE.Observation.Revision.image_subset_of_dependsOn,
  SHIGURE.Observation.Revision.Endpoint.possible_eq,
  SHIGURE.Observation.Revision.Endpoint.definite_iff,
  SHIGURE.Observation.Revision.Endpoint.value_eq,
  SHIGURE.Observation.Revision.Endpoint.tables_eq,
  SHIGURE.Observation.Revision.completion_image_eq,
  SHIGURE.Observation.Revision.depends_readings,
  SHIGURE.Observation.Revision.depends_select,
  SHIGURE.Observation.Revision.Constraint.graphUnique,
  SHIGURE.Observation.Revision.Constraint.graphUnique_local,
  SHIGURE.Observation.Revision.Constraint.graphTotal,
  SHIGURE.Observation.Revision.Constraint.graphTotal_local,
  SHIGURE.Observation.Revision.Constraint.graphDomain,
  SHIGURE.Observation.Revision.Constraint.graphDomain_local,
  SHIGURE.Observation.Revision.Constraint.rightUnique_iff,
  SHIGURE.Observation.Revision.Constraint.isTotal_iff,
  SHIGURE.Observation.Revision.Constraint.isPartial_iff,
  SHIGURE.Observation.Revision.Constraint.sharedSlot,
  SHIGURE.Observation.Revision.Constraint.sharedSlot_local,
  SHIGURE.Observation.Revision.Constraint.reference,
  SHIGURE.Observation.Revision.Constraint.reference_local,
  SHIGURE.Observation.Revision.Endpoint.inside,
  SHIGURE.Observation.Revision.Endpoint.outside,
  SHIGURE.Observation.Revision.Endpoint.restrict_mem_inside_iff,
  SHIGURE.Observation.Revision.Endpoint.restrict_mem_outside_iff,
  SHIGURE.Observation.Revision.Endpoint.outside_eq,
  SHIGURE.Observation.Revision.Endpoint.solutions_product_of_split,
  SHIGURE.Observation.Revision.Endpoint.solutions_product,
  SHIGURE.Observation.Revision.Endpoint.restrict_image_compl,
  SHIGURE.Observation.Revision.Endpoint.restrict_image_eq,
  SHIGURE.Observation.Revision.lookupOne,
  SHIGURE.Observation.Revision.lookupOne_iff,
  SHIGURE.Observation.Revision.target_required,
  SHIGURE.Observation.Revision.lookup_support,
  SHIGURE.Observation.Revision.first_target_insufficient,
  SHIGURE.Observation.Revision.shared,
  SHIGURE.Observation.Revision.shared_examples,
  SHIGURE.Observation.Revision.graph_checks,
  SHIGURE.Observation.Presentation.Adds,
  SHIGURE.Observation.Presentation.adds_iff,
  SHIGURE.Observation.Presentation.Adds.trans,
  SHIGURE.Observation.Presentation.Adds.subset,
  SHIGURE.Observation.Presentation.Span,
  SHIGURE.Observation.Presentation.span_iff,
  SHIGURE.Observation.Presentation.Span.subsets
]

end SHIGURE.AxiomAudit.Part6Revision

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6Revision
