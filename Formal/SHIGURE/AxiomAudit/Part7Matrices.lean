import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.FiniteDetermination.RepairAction
import Formal.SHIGURE.Part7.FiniteDetermination.RepairActualPair
import Formal.SHIGURE.Part7.FiniteDetermination.RepairAlgorithm
import Formal.SHIGURE.Part7.FiniteDetermination.RepairBases
import Formal.SHIGURE.Part7.FiniteDetermination.RepairCertificateTests
import Formal.SHIGURE.Part7.FiniteDetermination.RepairChartAction
import Formal.SHIGURE.Part7.FiniteDetermination.RepairCochains
import Formal.SHIGURE.Part7.FiniteDetermination.RepairCoordinates
import Formal.SHIGURE.Part7.FiniteDetermination.RepairElimination
import Formal.SHIGURE.Part7.FiniteDetermination.RepairEncoding
import Formal.SHIGURE.Part7.FiniteDetermination.RepairExamples
import Formal.SHIGURE.Part7.FiniteDetermination.RepairGroupoid
import Formal.SHIGURE.Part7.FiniteDetermination.RepairInfeasible
import Formal.SHIGURE.Part7.FiniteDetermination.RepairKernel
import Formal.SHIGURE.Part7.FiniteDetermination.RepairMatrices
import Formal.SHIGURE.Part7.FiniteDetermination.RepairNative
import Formal.SHIGURE.Part7.FiniteDetermination.RepairStored

/-! # Kernel audit for finite matrix reconstruction over effective fields (Theorem 23.2) -/

namespace SHIGURE.AxiomAudit.Part7Matrices

open Matrix Smith RepairMatrices

/-- The inconsistent rational demand on a one-by-one zero matrix yields an actual row. -/
theorem check_rational_failure :
    ∃ ψ, eliminate (0 : Mat ℚ 1 1) 1 = .inr ψ ∧ ψ ⬝ᵥ 1 ≠ 0 :=
  rational_zero_row.2

/-- Identical rational matrices produce a solution table and a dual row on
distinct inputs with the stored implementation. -/
theorem check_stored_network :
    (∃ x, (Test.network ℚ).runStored 0 = .inl ((Test.network ℚ).table x)) ∧
    ∃ ψ, (Test.network ℚ).runStored 1 = .inr ψ ∧
      ψ ᵥ* (Test.network ℚ).D = 0 ∧ ψ ⬝ᵥ 1 ≠ 0 := by
  simp only [System.runStored_eq]
  exact Test.computed_demands ℚ

#shigure_assert_standard_axioms_of [
  SHIGURE.RepairMatrices.distinct_translations,
  SHIGURE.RepairMatrices.mapAction,
  SHIGURE.RepairMatrices.mapAction_value,
  SHIGURE.RepairMatrices.mapAction_label,
  SHIGURE.RepairMatrices.actionEquivalence,
  SHIGURE.RepairMatrices.actionEquivalence_bijective,
  SHIGURE.RepairMatrices.actionEquivalence_value,
  SHIGURE.RepairMatrices.actionEquivalence_label,
  SHIGURE.RepairMatrices.stabilizerEquiv,
  SHIGURE.RepairMatrices.stabilizerEquiv_label,
  SHIGURE.Ariadne.Network.Tests.repair_matrix_actual_pair,
  SHIGURE.Ariadne.Network.Tests.computed_pair_zero_false,
  SHIGURE.RepairMatrices.System.table,
  SHIGURE.RepairMatrices.System.run,
  SHIGURE.RepairMatrices.System.run_left,
  SHIGURE.RepairMatrices.System.run_right,
  SHIGURE.RepairMatrices.System.run_coordinates,
  SHIGURE.RepairMatrices.System.run_labels,
  SHIGURE.RepairMatrices.System.pivot_bounds,
  SHIGURE.RepairMatrices.System.run_spec,
  SHIGURE.RepairMatrices.System.run_success,
  SHIGURE.RepairMatrices.System.run_failure,
  SHIGURE.RepairMatrices.System.table_bases,
  SHIGURE.RepairMatrices.System.runWithZeroTest,
  SHIGURE.RepairMatrices.System.runWithZeroTest_eq,
  SHIGURE.RepairMatrices.kernelCoordinates,
  SHIGURE.RepairMatrices.System.Action,
  SHIGURE.RepairMatrices.System.objectCoordinates,
  SHIGURE.RepairMatrices.System.objectCoordinates_value,
  SHIGURE.RepairMatrices.System.objectCoordinates_symm,
  SHIGURE.RepairMatrices.System.parameterAction,
  SHIGURE.RepairMatrices.System.parameterAction_spec,
  SHIGURE.RepairMatrices.System.arrowCoordinates,
  SHIGURE.RepairMatrices.System.identity_label,
  SHIGURE.RepairMatrices.System.composition_label,
  SHIGURE.RepairMatrices.System.autCoordinates,
  SHIGURE.RepairMatrices.System.autCoordinates_vertex,
  SHIGURE.Ariadne.InputFamily.repair_matrix_bases,
  SHIGURE.RepairMatrices.Test.stabilizer_tests,
  SHIGURE.RepairMatrices.Test.row_tests,
  SHIGURE.RepairMatrices.encode_action,
  SHIGURE.Ariadne.InputFamily.repair_matrix_action,
  SHIGURE.RepairMatrices.encode,
  SHIGURE.RepairMatrices.permitted,
  SHIGURE.RepairMatrices.shift,
  SHIGURE.RepairMatrices.encode_injective,
  SHIGURE.RepairMatrices.encode_equation,
  SHIGURE.RepairMatrices.encode_conditions,
  SHIGURE.RepairMatrices.decode_pair,
  SHIGURE.RepairMatrices.encode_pair,
  SHIGURE.RepairMatrices.labelCoordinates,
  SHIGURE.RepairMatrices.labelCoordinates_val,
  SHIGURE.RepairMatrices.labelCoordinates_effect,
  SHIGURE.RepairMatrices.action_chain,
  SHIGURE.RepairMatrices.kernel_basis_on_chart,
  SHIGURE.RepairMatrices.original_bases,
  SHIGURE.RepairMatrices.nullity,
  SHIGURE.RepairMatrices.directions,
  SHIGURE.RepairMatrices.readFree,
  SHIGURE.RepairMatrices.eliminate,
  SHIGURE.RepairMatrices.substitute,
  SHIGURE.RepairMatrices.recover,
  SHIGURE.RepairMatrices.rational_zero_row,
  SHIGURE.RepairMatrices.pivot_bound,
  SHIGURE.RepairMatrices.directions_zero,
  SHIGURE.RepairMatrices.directions_basis,
  SHIGURE.RepairMatrices.readFree_directions,
  SHIGURE.RepairMatrices.directions_readFree_iff,
  SHIGURE.RepairMatrices.kernel_iff_existsUnique,
  SHIGURE.RepairMatrices.substitute_apply,
  SHIGURE.RepairMatrices.substitute_add,
  SHIGURE.RepairMatrices.recover_substitute,
  SHIGURE.RepairMatrices.substitute_solves,
  SHIGURE.RepairMatrices.substitute_recover,
  SHIGURE.RepairMatrices.solutionCoordinates,
  SHIGURE.RepairMatrices.eliminate_left,
  SHIGURE.RepairMatrices.quotient_row_zero,
  SHIGURE.RepairMatrices.eliminate_right,
  SHIGURE.RepairMatrices.row_eq_dual,
  SHIGURE.RepairMatrices.no_solution_of_row,
  SHIGURE.RepairMatrices.infeasible_iff,
  SHIGURE.RepairMatrices.soluble_iff,
  SHIGURE.Ariadne.InputFamily.repair_matrix_conditions,
  SHIGURE.Ariadne.InputFamily.repairSystem,
  SHIGURE.Ariadne.InputFamily.repair_matrix_chain,
  SHIGURE.Ariadne.InputFamily.repair_matrix_labels,
  SHIGURE.RepairMatrices.field_advance_finishes,
  SHIGURE.RepairMatrices.fieldForm_rank_step,
  SHIGURE.RepairMatrices.field_pivot_step,
  SHIGURE.RepairMatrices.Test.computed_demands,
  SHIGURE.RepairMatrices.Test.computed_labels,
  SHIGURE.RepairMatrices.Test.chain,
  SHIGURE.RepairMatrices.Test.point,
  SHIGURE.RepairMatrices.Test.point_injective,
  SHIGURE.RepairMatrices.Test.transitive,
  SHIGURE.RepairMatrices.Test.nontrivial_aut,
  SHIGURE.RepairMatrices.Test.empty,
  SHIGURE.RepairMatrices.System.transport_aut,
  SHIGURE.Ariadne.InputFamily.repair_matrix_equivalence,
  SHIGURE.Ariadne.InputFamily.repair_matrix_automorphisms,
  SHIGURE.RepairMatrices.encode_solvable,
  SHIGURE.RepairMatrices.originalRow,
  SHIGURE.RepairMatrices.originalRow_spec,
  SHIGURE.RepairMatrices.row_failure_iff,
  SHIGURE.RepairMatrices.System.labelCount,
  SHIGURE.RepairMatrices.System.vertexBasis,
  SHIGURE.RepairMatrices.System.action,
  SHIGURE.RepairMatrices.System.readPair,
  SHIGURE.RepairMatrices.System.stabilizerBasis,
  SHIGURE.RepairMatrices.System.stabilizerBasis_mulVec,
  SHIGURE.RepairMatrices.System.append_pair,
  SHIGURE.RepairMatrices.System.pair_spec,
  SHIGURE.RepairMatrices.System.readPair_apply,
  SHIGURE.RepairMatrices.System.pair_readPair,
  SHIGURE.RepairMatrices.System.mem_labels_iff,
  SHIGURE.RepairMatrices.System.mem_stabilizer_iff,
  SHIGURE.RepairMatrices.System.vertexBasis_injective,
  SHIGURE.RepairMatrices.System.vertex_basis,
  SHIGURE.RepairMatrices.System.stabilizer_basis,
  SHIGURE.RepairMatrices.System.readVertex,
  SHIGURE.RepairMatrices.System.vertex_readVertex,
  SHIGURE.RepairMatrices.System.vertexCoordinates,
  SHIGURE.RepairMatrices.System.vertexCoordinates_val,
  SHIGURE.RepairMatrices.System.labels,
  SHIGURE.RepairMatrices.System.stabilizer,
  SHIGURE.RepairMatrices.System.joint,
  SHIGURE.RepairMatrices.Test.network,
  SHIGURE.RepairMatrices.Test.equal_ends,
  SHIGURE.RepairMatrices.Test.unequal_ends,
  SHIGURE.RepairMatrices.Test.moving_fixed,
  SHIGURE.RepairMatrices.Test.isolated,
  SHIGURE.RepairMatrices.Test.two_demands,
  SHIGURE.RepairMatrices.System.mem_labels,
  SHIGURE.RepairMatrices.System.mem_stabilizer,
  SHIGURE.RepairMatrices.System.joint_mulVec,
  SHIGURE.RepairMatrices.System.joint_zero_iff,
  SHIGURE.RepairMatrices.System.mem_labels_iff_joint,
  SHIGURE.Ariadne.InputFamily.repair_matrix_demand,
  SHIGURE.Ariadne.InputFamily.repair_matrix_success,
  SHIGURE.Ariadne.InputFamily.repair_matrix_corrections,
  SHIGURE.Ariadne.InputFamily.repair_matrix_failure,
  SHIGURE.RepairMatrices.System.runStored,
  SHIGURE.RepairMatrices.System.runStored_eq
]

end SHIGURE.AxiomAudit.Part7Matrices

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Matrices
