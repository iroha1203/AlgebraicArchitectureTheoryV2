import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.OccurrenceIdentity.ClosureRules
import Formal.SHIGURE.Part6.OccurrenceIdentity.ConflictSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.DerivationExamples
import Formal.SHIGURE.Part6.OccurrenceIdentity.EmptyOutput
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteClosureDerivation
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRecords
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteSaturation
import Formal.SHIGURE.Part6.OccurrenceIdentity.PrimitiveOccurrences
import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientRecords
import Formal.SHIGURE.Part6.OccurrenceIdentity.RecordExamples

/-! # Kernel audit for occurrence records and their finite closure (§17.1) -/

namespace SHIGURE.AxiomAudit.Part6OccurrenceIdentity

/-- Check nonexistence of a total extension in the empty-output example of §17.1. -/
theorem check_nonempty :
    ¬ ∃ A : Structure Occurrence.EmptyOutput.sig, A.carrier = Occurrence.EmptyOutput.carrier :=
  Occurrence.EmptyOutput.no_extension

#shigure_assert_standard_axioms_of [
  SHIGURE.Occurrence.Origin,
  SHIGURE.Occurrence.Inference,
  SHIGURE.Occurrence.Enumeration.outputs,
  SHIGURE.Occurrence.Enumeration.equivalences,
  SHIGURE.Occurrence.Enumeration.rules,
  SHIGURE.Occurrence.Enumeration.equivalences_iff,
  SHIGURE.Occurrence.Enumeration.outputs_iff,
  SHIGURE.Occurrence.Enumeration.equivalence_of_closed,
  SHIGURE.Occurrence.Enumeration.rules_iff,
  SHIGURE.Occurrence.Conflict,
  SHIGURE.Occurrence.Conflict.pairs,
  SHIGURE.Occurrence.Conflict.Genuine,
  SHIGURE.Occurrence.Conflict.Genuine.not_compatible,
  SHIGURE.Occurrence.Enumeration.findConflict,
  SHIGURE.Occurrence.Enumeration.findConflict_sound,
  SHIGURE.Occurrence.Enumeration.findConflict_none_iff,
  SHIGURE.Occurrence.RecordExamples.compute_success,
  SHIGURE.Occurrence.RecordExamples.compute_failure,
  SHIGURE.Occurrence.RecordExamples.compute_output,
  SHIGURE.Occurrence.EmptyOutput.fixed_endpoints,
  SHIGURE.Occurrence.EmptyOutput.sig,
  SHIGURE.Occurrence.EmptyOutput.carrier,
  SHIGURE.Occurrence.EmptyOutput.records,
  SHIGURE.Occurrence.EmptyOutput.equality_bound,
  SHIGURE.Occurrence.EmptyOutput.consistent,
  SHIGURE.Occurrence.EmptyOutput.conflict,
  SHIGURE.Occurrence.EmptyOutput.no_extension,
  SHIGURE.Occurrence.Enumeration.pairs,
  SHIGURE.Occurrence.Enumeration.computed,
  SHIGURE.Occurrence.Enumeration.mem_pairs_iff,
  SHIGURE.Occurrence.Enumeration.decideClosure,
  SHIGURE.Occurrence.Enumeration.diagnose,
  SHIGURE.Occurrence.Enumeration.diagnose_step,
  SHIGURE.Occurrence.Enumeration.diagnose_none_iff,
  SHIGURE.Occurrence.Enumeration.diagnose_some,
  SHIGURE.Occurrence.Pair,
  SHIGURE.Occurrence.Enumeration,
  SHIGURE.Occurrence.coordinates,
  SHIGURE.Occurrence.coordinates_iff,
  SHIGURE.Occurrence.coordinates_related,
  SHIGURE.Occurrence.Rule,
  SHIGURE.Occurrence.Rule.trace,
  SHIGURE.Occurrence.Rule.trace_induction,
  SHIGURE.Occurrence.Rule.trace_step,
  SHIGURE.Occurrence.Rule.trace_subset,
  SHIGURE.Occurrence.Rule.trace_nodup,
  SHIGURE.Occurrence.Rule.trace_least,
  SHIGURE.Occurrence.Rule.trace_closed,
  SHIGURE.Occurrence.Table,
  SHIGURE.Occurrence.Table.context,
  SHIGURE.Occurrence.System,
  SHIGURE.Occurrence.Related,
  SHIGURE.Occurrence.project,
  SHIGURE.Occurrence.project_eq_iff,
  SHIGURE.Occurrence.System.Functional,
  SHIGURE.Occurrence.System.Extends,
  SHIGURE.Occurrence.System.Compatible,
  SHIGURE.Occurrence.System.imageRows,
  SHIGURE.Occurrence.System.Separated,
  SHIGURE.Occurrence.System.closure,
  SHIGURE.Occurrence.System.closure_extends,
  SHIGURE.Occurrence.System.closure_functional,
  SHIGURE.Occurrence.System.closure_le,
  SHIGURE.Occurrence.System.project_mem_imageRows_iff,
  SHIGURE.Occurrence.System.imageRows_output_domain,
  SHIGURE.Occurrence.System.functional_iff_imageRows_singleValued,
  SHIGURE.Occurrence.System.closure_imageRows_singleValued,
  SHIGURE.Occurrence.System.separated_iff_compatible,
  SHIGURE.Occurrence.System.closure_separated_iff,
  SHIGURE.Occurrence.System.project_eq_of_closure,
  SHIGURE.Occurrence.System.not_separated_of_not_compatible_closure,
  SHIGURE.Occurrence.RecordExamples.sig,
  SHIGURE.Occurrence.RecordExamples.carrier,
  SHIGURE.Occurrence.RecordExamples.a,
  SHIGURE.Occurrence.RecordExamples.b,
  SHIGURE.Occurrence.RecordExamples.c,
  SHIGURE.Occurrence.RecordExamples.graph,
  SHIGURE.Occurrence.RecordExamples.row,
  SHIGURE.Occurrence.RecordExamples.rows,
  SHIGURE.Occurrence.RecordExamples.records,
  SHIGURE.Occurrence.RecordExamples.enumeration,
  SHIGURE.Occurrence.RecordExamples.equality,
  SHIGURE.Occurrence.RecordExamples.partition,
  SHIGURE.Occurrence.RecordExamples.request_test,
  SHIGURE.Occurrence.RecordExamples.functional_equality,
  SHIGURE.Occurrence.RecordExamples.not_functional_equality,
  SHIGURE.Occurrence.RecordExamples.compatible_partition,
  SHIGURE.Occurrence.RecordExamples.compatible_without_request,
  SHIGURE.Occurrence.RecordExamples.outputs_related,
  SHIGURE.Occurrence.RecordExamples.not_functional_partition,
  SHIGURE.Occurrence.RecordExamples.signed_rows_test,
  SHIGURE.Occurrence.RecordExamples.incompatible_with_request,
  SHIGURE.Occurrence.RecordExamples.separated_test
]

end SHIGURE.AxiomAudit.Part6OccurrenceIdentity

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6OccurrenceIdentity
