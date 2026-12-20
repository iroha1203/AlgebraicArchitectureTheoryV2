import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Linear.Complex
import Formal.SHIGURE.Part6.RepairObservation.Linear.Diagonal
import Formal.SHIGURE.Part6.RepairObservation.Linear.Equation
import Formal.SHIGURE.Part6.RepairObservation.Linear.Evidence
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native
import Formal.SHIGURE.Part6.RepairObservation.Linear.Period
import Formal.SHIGURE.Part6.RepairObservation.Linear.Probes

/-! # Kernel audit for obstructions and dual periods of repairs -/

namespace SHIGURE.AxiomAudit.Part6RepairObstruction

/-- Theorem 21.3. A dual certificate detects precisely the impossible inputs. -/
theorem check_certificate {k V H Y : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    [AddCommGroup Y] [Module k Y] (E : Correction k V H Y) (v : V) :
    ¬ E.Solvable v ↔ ∃ ψ : Module.Dual k Y, ψ.comp E.D = 0 ∧ ψ (E.rhs v) ≠ 0 :=
  E.impossible_iff v

#shigure_assert_standard_axioms_of [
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
  SHIGURE.Correction.solvable_iff_probes
]

end SHIGURE.AxiomAudit.Part6RepairObstruction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RepairObstruction
