import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Effective.Cokernel
import Formal.SHIGURE.Part6.RepairObservation.Effective.DiagonalEvidence
import Formal.SHIGURE.Part6.RepairObservation.Effective.Dual
import Formal.SHIGURE.Part6.RepairObservation.Effective.FiniteEvidence
import Formal.SHIGURE.Part6.RepairObservation.Effective.RepairEvidence
import Formal.SHIGURE.Part6.RepairObservation.Linear.Complex
import Formal.SHIGURE.Part6.RepairObservation.Linear.Diagonal
import Formal.SHIGURE.Part6.RepairObservation.Linear.Equation
import Formal.SHIGURE.Part6.RepairObservation.Linear.Evaluation
import Formal.SHIGURE.Part6.RepairObservation.Linear.Evidence
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native
import Formal.SHIGURE.Part6.RepairObservation.Linear.Period
import Formal.SHIGURE.Part6.RepairObservation.Linear.Probes
import Formal.SHIGURE.Part6.RepairObservation.Restore.Coordinates

/-! # Kernel audit for obstructions and dual periods of repairs -/

namespace SHIGURE.AxiomAudit.Part6RepairObstruction

/-- Theorem 21.3. A dual certificate detects precisely the impossible inputs. -/
theorem check_certificate {k V H Y : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    [AddCommGroup Y] [Module k Y] (E : Correction k V H Y) (v : V) :
    ¬ E.Solvable v ↔ ∃ ψ : Module.Dual k Y, ψ.comp E.D = 0 ∧ ψ (E.rhs v) ≠ 0 :=
  E.impossible_iff v

/-- Section 21.2. Opposite readings yield a computed left kernel element. -/
theorem check_computed (k : Type) [Field k] (zero : ∀ x : k, Decidable (x = 0)) :
    ∃ ψ, (Correction.Diagonal.problem k).computedDual (LinearEquiv.finTwoArrow k k).symm
        (LinearEquiv.finTwoArrow k k).symm zero (0, 1) = some ψ ∧
      ψ.comp (Correction.Diagonal.problem k).D = 0 ∧ ψ (0, 1) ≠ 0 :=
  Correction.Diagonal.computed_failure k zero

#shigure_assert_standard_axioms_of [
  SHIGURE.Correction.Effective.quotientMatrix,
  SHIGURE.Correction.Effective.quotientMatrix_apply,
  SHIGURE.Correction.Effective.quotientMatrix_zero_iff,
  SHIGURE.Correction.Effective.quotientMatrix_ker,
  SHIGURE.Correction.Effective.liftQuotient,
  SHIGURE.Correction.Effective.quotientMatrix_lift,
  SHIGURE.Correction.Effective.quotientEquiv,
  SHIGURE.Correction.Effective.quotientEquiv_mk,
  SHIGURE.Correction.Diagonal.computed_success,
  SHIGURE.Correction.Diagonal.computed_failure,
  SHIGURE.Correction.Effective.functional,
  SHIGURE.Correction.Effective.functional_apply,
  SHIGURE.Correction.Effective.functional_comp,
  SHIGURE.Correction.Effective.left_kernel_iff,
  SHIGURE.Correction.Effective.dual,
  SHIGURE.Correction.Effective.dual_none_iff,
  SHIGURE.Correction.Effective.dual_some,
  SHIGURE.Correction.Effective.dual_of_failure,
  SHIGURE.Correction.computedDual,
  SHIGURE.Correction.computedDual_none_iff,
  SHIGURE.Correction.computedDual_some,
  SHIGURE.Correction.impossible_iff_computed,
  SHIGURE.Ariadne.InputFamily.repair_iff_computed,
  SHIGURE.Ariadne.InputFamily.no_repair_iff_computed,
  SHIGURE.Correction.short,
  SHIGURE.Correction.complex,
  SHIGURE.Correction.complex_zero,
  SHIGURE.Correction.complex_one,
  SHIGURE.Correction.closed,
  SHIGURE.Correction.closed_val,
  SHIGURE.Correction.residualClass,
  SHIGURE.Correction.residualClass_surjective,
  SHIGURE.Correction.residualClass_ker,
  SHIGURE.Correction.cohomology,
  SHIGURE.Correction.cohomology_obstruction,
  SHIGURE.Correction.Diagonal.problem,
  SHIGURE.Correction.Diagonal.correction,
  SHIGURE.Correction.Diagonal.rhs,
  SHIGURE.Correction.Diagonal.difference,
  SHIGURE.Correction.Diagonal.difference_apply,
  SHIGURE.Correction.Diagonal.left_null,
  SHIGURE.Correction.Diagonal.solvable,
  SHIGURE.Correction.Diagonal.contrast,
  SHIGURE.Correction.Diagonal.distinct_kernels,
  SHIGURE.Correction,
  SHIGURE.Correction.D,
  SHIGURE.Correction.B,
  SHIGURE.Correction.b,
  SHIGURE.Correction.rhs,
  SHIGURE.Correction.rhs_add,
  SHIGURE.Correction.rhs_sub,
  SHIGURE.Correction.Solvable,
  SHIGURE.Correction.solvable_iff_mem,
  SHIGURE.Correction.obstruction,
  SHIGURE.Correction.direction,
  SHIGURE.Correction.solvable_iff,
  SHIGURE.Correction.direction_eq_zero,
  SHIGURE.Correction.obstruction_add,
  SHIGURE.Correction.obstruction_at,
  SHIGURE.Correction.obstruction_sub,
  SHIGURE.Correction.directionsEquiv,
  SHIGURE.Correction.directionsEquiv_mk,
  SHIGURE.Correction.rhs_apply,
  SHIGURE.Correction.homogeneous_rhs,
  SHIGURE.Correction.annihilates,
  SHIGURE.Correction.normalized,
  SHIGURE.Correction.impossible_iff,
  SHIGURE.Correction.all_zero_iff,
  SHIGURE.Ariadne.InputFamily.correctionProblem,
  SHIGURE.Ariadne.InputFamily.obstruction_eq,
  SHIGURE.Ariadne.InputFamily.direction_zero_iff,
  SHIGURE.Ariadne.InputFamily.repair_iff,
  SHIGURE.Ariadne.InputFamily.repair_displacement,
  SHIGURE.Ariadne.InputFamily.no_repair_iff,
  SHIGURE.Correction.mem_cycle,
  SHIGURE.Correction.cycle,
  SHIGURE.Correction.cycle_apply,
  SHIGURE.Correction.period,
  SHIGURE.Correction.period_eq,
  SHIGURE.Correction.period_query,
  SHIGURE.Correction.period_difference,
  SHIGURE.Correction.recover_obstruction,
  SHIGURE.Correction.solvable_iff_period,
  SHIGURE.Correction.obstructionDual,
  SHIGURE.Correction.obstructionDual_apply,
  SHIGURE.Correction.span_dual_iff,
  SHIGURE.Correction.period_readings,
  SHIGURE.Correction.period_sufficient,
  SHIGURE.Correction.solvable_iff_probes,
  SHIGURE.Correction.coordinateMatrix,
  SHIGURE.Correction.coordinateMatrix_apply,
  SHIGURE.Correction.coordinateMatrix_mulVec,
  SHIGURE.Correction.coordinateMatrix_encode,
  SHIGURE.Correction.coordinateMatrix_eq_iff,
  SHIGURE.Correction.coordinateMatrix_kills,
  SHIGURE.Correction.coordinateRows,
  SHIGURE.Correction.coordinateRows_apply,
  SHIGURE.Correction.coordinateRows_mulVec,
  SHIGURE.Correction.coordinateRows_matches
]

end SHIGURE.AxiomAudit.Part6RepairObstruction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RepairObstruction
