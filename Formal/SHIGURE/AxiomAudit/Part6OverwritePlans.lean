import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.OverwritePareto.Network.Compile
import Formal.SHIGURE.Part6.OverwritePareto.Network.CompileTable
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Alignment
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Decode
import Formal.SHIGURE.Part6.OverwritePareto.Plans.ExactDecoder
import Formal.SHIGURE.Part6.OverwritePareto.Plans.ExactRows
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Failure
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Family
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Field
import Formal.SHIGURE.Part6.OverwritePareto.Plans.FieldTest
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Frontier
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Input
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Integer
import Formal.SHIGURE.Part6.OverwritePareto.Plans.IntegerTable
import Formal.SHIGURE.Part6.OverwritePareto.Plans.IntegerTest
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Mismatch
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Pairwise
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Parallel
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalFailure
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalField
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalInteger
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Prices
import Formal.SHIGURE.Part6.OverwritePareto.Plans.RejectedWrites
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Rejection
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Selectable
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Simultaneous
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Solver
import Formal.SHIGURE.Part6.OverwritePareto.Plans.TableFailure
import Formal.SHIGURE.Part6.OverwritePareto.Plans.TableTest
import Formal.SHIGURE.Part6.OverwritePareto.Plans.ThreePlans
import Formal.SHIGURE.Part6.OverwritePareto.Plans.ThreePrices
import Formal.SHIGURE.Part6.OverwritePareto.Plans.ThreeScopes
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Written

/-! # Kernel audit for producing actual field and integer overwrites -/

namespace SHIGURE.AxiomAudit.Part6OverwritePlans

open Ariadne.Overwrite.FiniteParallel
open scoped SHIGURE.Ariadne.Overwrite

/-- Theorem 21.34. The compiled solver accepts the empty schedule for the full designation. -/
theorem check_full (k : Type) [Field k] [DecidableEq k] :
    ∃ d, runField k true [] = some d :=
  field_both k

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.Primitives.compiled,
  SHIGURE.Ariadne.Network.Primitives.compiled_matrix,
  SHIGURE.Ariadne.Network.Primitives.compiled_rhs,
  SHIGURE.Ariadne.Network.Primitives.compiled_law,
  SHIGURE.Ariadne.Network.Primitives.compiled_encoded,
  SHIGURE.Ariadne.Overwrite.compiled_arrays,
  SHIGURE.Ariadne.Network.Primitives.compiled_stack,
  SHIGURE.Ariadne.Network.Primitives.commonValues,
  SHIGURE.Ariadne.Network.Primitives.commonValues_apply,
  SHIGURE.Ariadne.Network.Primitives.physicalSolver,
  SHIGURE.Ariadne.Network.Primitives.physicalSolver_apply,
  SHIGURE.Ariadne.Network.Primitives.physicalSolver_spec,
  SHIGURE.Ariadne.Network.Primitives.physical_table,
  SHIGURE.Ariadne.Network.Primitives.checkSlopes,
  SHIGURE.Ariadne.Network.Primitives.checkSlopes_iff,
  SHIGURE.Ariadne.Network.Primitives.checkSlopes_failure,
  SHIGURE.Overwrite.Pareto.decoded,
  SHIGURE.Overwrite.Pareto.decoded_some,
  SHIGURE.Overwrite.Pareto.decoded_none,
  SHIGURE.Overwrite.Pareto.Solves.decoded,
  SHIGURE.Correction.Effective.Data.exactMatrix_iff,
  SHIGURE.Correction.Effective.Data.exactOutput,
  SHIGURE.Correction.Effective.Data.exactOutput_valid,
  SHIGURE.Correction.Effective.Data.exactDecoder,
  SHIGURE.Correction.Effective.Data.exactDecoder_spec,
  SHIGURE.Correction.Effective.Data.exactDecoder_none_iff,
  SHIGURE.Correction.Effective.Data.exactMatrix,
  SHIGURE.Correction.Effective.Data.exactMatrix_eq,
  SHIGURE.Correction.Effective.Data.exactMatrix_zero_iff,
  SHIGURE.Correction.Effective.Data.exactDirection,
  SHIGURE.Correction.Effective.Data.exactDirection_none_iff,
  SHIGURE.Correction.Effective.Data.exactDirection_some,
  SHIGURE.Overwrite.Pareto.failureData,
  SHIGURE.Overwrite.Pareto.failureData_empty,
  SHIGURE.Overwrite.Pareto.failureData_some,
  SHIGURE.Overwrite.Pareto.failureData_iff,
  SHIGURE.Overwrite.Pareto.domain,
  SHIGURE.Overwrite.Pareto.equation,
  SHIGURE.Overwrite.Pareto.domain_unconstrained,
  SHIGURE.Overwrite.Pareto.atPoint,
  SHIGURE.Overwrite.Pareto.atPoint_equation,
  SHIGURE.Overwrite.Pareto.atPoint_family,
  SHIGURE.Overwrite.Pareto.empty_domain_iff,
  SHIGURE.Overwrite.Pareto.fieldSolver,
  SHIGURE.Overwrite.Pareto.fieldSolver_of_none,
  SHIGURE.Overwrite.Pareto.fieldSolver_of_some,
  SHIGURE.Overwrite.Pareto.fieldSolver_spec,
  SHIGURE.Overwrite.Pareto.fieldSolver_empty,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.covers,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.runField,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.field_first,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.field_both,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.minimal_iff,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.result,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.line,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.line_mem,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.needs_input,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.common_zero,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.designated,
  SHIGURE.Overwrite.Pareto.integerSolver,
  SHIGURE.Overwrite.Pareto.integerSolver_of_none,
  SHIGURE.Overwrite.Pareto.integerSolver_of_some,
  SHIGURE.Overwrite.Pareto.integerSolver_spec,
  SHIGURE.Overwrite.Pareto.integerSolver_empty,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.network,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.input,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.edges,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.Values,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.law,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.unchanged,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.reset,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.must_read,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.question,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.runInteger,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.integer_first,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.integer_both,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.opposed,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.rejected,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.failure,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.immediate,
  SHIGURE.Ariadne.Overwrite.ThreeRows.network,
  SHIGURE.Ariadne.Overwrite.ThreeRows.input,
  SHIGURE.Ariadne.Overwrite.ThreeRows.Values,
  SHIGURE.Ariadne.Overwrite.ThreeRows.law,
  SHIGURE.Ariadne.Overwrite.ThreeRows.face_iff,
  SHIGURE.Ariadne.Overwrite.ThreeRows.pair,
  SHIGURE.Ariadne.Overwrite.ThreeRows.no_common,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.key,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.rows,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.data,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.check,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.first_write,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.no_failure,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.both_write,
  SHIGURE.Ariadne.Network.Primitives.no_common_written,
  SHIGURE.Ariadne.Network.Primitives.failedWrites,
  SHIGURE.Ariadne.Network.Primitives.failedWrites_some,
  SHIGURE.Ariadne.Network.Primitives.fieldWrites,
  SHIGURE.Ariadne.Network.Primitives.fieldWrites_reject_iff,
  SHIGURE.Ariadne.Network.Primitives.fieldWrites_spec,
  SHIGURE.Ariadne.Network.Primitives.integerWrites,
  SHIGURE.Ariadne.Network.Primitives.integerWrites_reject_iff,
  SHIGURE.Ariadne.Network.Primitives.integerWrites_spec,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.charge,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.runField_spec,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.sufficient,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.attainable_iff,
  SHIGURE.Ariadne.Network.Primitives.fieldWrites_rejected,
  SHIGURE.Ariadne.Network.Primitives.integerWrites_rejected,
  SHIGURE.Overwrite.Pareto.fieldSolver_reject_iff,
  SHIGURE.Overwrite.Pareto.integerSolver_reject_iff,
  SHIGURE.Ariadne.Network.Primitives.withinScope,
  SHIGURE.Ariadne.Network.Primitives.withinScope_aligned,
  SHIGURE.Ariadne.Network.Primitives.withinScope_mismatch,
  SHIGURE.Ariadne.Network.Primitives.withinScope_spec,
  SHIGURE.Ariadne.Overwrite.ThreeRows.sufficient_iff,
  SHIGURE.Ariadne.Overwrite.ThreeRows.inputs,
  SHIGURE.Ariadne.Overwrite.ThreeRows.edges,
  SHIGURE.Ariadne.Overwrite.ThreeRows.covered,
  SHIGURE.Ariadne.Overwrite.ThreeRows.permitted,
  SHIGURE.Ariadne.Overwrite.ThreeRows.search,
  SHIGURE.Ariadne.Overwrite.ThreeRows.search_iff,
  SHIGURE.Ariadne.Overwrite.ThreeRows.failed,
  SHIGURE.Ariadne.Network.Primitives.writtenSolver,
  SHIGURE.Ariadne.Network.Primitives.writtenSolver_aligned,
  SHIGURE.Ariadne.Network.Primitives.writtenSolver_mismatch,
  SHIGURE.Ariadne.Network.Primitives.writtenSolver_reject_iff,
  SHIGURE.Ariadne.Network.Primitives.writtenSolver_spec,
  SHIGURE.Overwrite.Pareto.Solves.changeDecidableEq,
  SHIGURE.Ariadne.Network.Primitives.failedRow,
  SHIGURE.Ariadne.Network.Primitives.withinScope_reject_iff,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.inputs,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.covered,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.bit,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.search,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.writes_pair,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.rejected,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.rejected_row,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.distinguished,
  SHIGURE.Ariadne.Overwrite.FiniteParallel.Table.shared,
  SHIGURE.Ariadne.Overwrite.TwoReadings.all_questions,
  SHIGURE.Ariadne.Overwrite.TwoReadings.all_scopes,
  SHIGURE.Ariadne.Overwrite.TwoReadings.run,
  SHIGURE.Ariadne.Overwrite.TwoReadings.run_spec,
  SHIGURE.Ariadne.Overwrite.TwoReadings.result,
  SHIGURE.Ariadne.Overwrite.TwoReadings.askCost,
  SHIGURE.Ariadne.Overwrite.TwoReadings.fee,
  SHIGURE.Ariadne.Overwrite.TwoReadings.minimum_one,
  SHIGURE.Ariadne.Overwrite.TwoReadings.minimum_both,
  SHIGURE.Ariadne.Overwrite.TwoReadings.reduced_prices,
  SHIGURE.Ariadne.Overwrite.TwoReadings.minimal_iff,
  SHIGURE.Ariadne.Overwrite.TwoReadings.plane,
  SHIGURE.Ariadne.Overwrite.TwoReadings.plane_mem,
  SHIGURE.Ariadne.Overwrite.TwoReadings.network,
  SHIGURE.Ariadne.Overwrite.TwoReadings.edge,
  SHIGURE.Ariadne.Overwrite.TwoReadings.target,
  SHIGURE.Ariadne.Overwrite.TwoReadings.named,
  SHIGURE.Ariadne.Overwrite.TwoReadings.law_iff,
  SHIGURE.Ariadne.Overwrite.TwoReadings.one_iff,
  SHIGURE.Ariadne.Overwrite.TwoReadings.reading,
  SHIGURE.Ariadne.Overwrite.TwoReadings.sufficient_one,
  SHIGURE.Ariadne.Overwrite.TwoReadings.sufficient_both,
  SHIGURE.Ariadne.Network.Primitives.Writes,
  SHIGURE.Ariadne.Network.Primitives.writes_some,
  SHIGURE.Ariadne.Network.Primitives.writes_none,
  SHIGURE.Ariadne.Network.Primitives.writeOrder,
  SHIGURE.Ariadne.Network.Primitives.writeOrder_some,
  SHIGURE.Ariadne.Network.Primitives.ordered_writes
]

end SHIGURE.AxiomAudit.Part6OverwritePlans

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6OverwritePlans
