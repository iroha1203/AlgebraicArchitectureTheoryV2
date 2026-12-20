import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Linear.EquationCases
import Formal.SHIGURE.Part6.RepairObservation.Linear.EquationFibers
import Formal.SHIGURE.Part6.RepairObservation.Linear.Section
import Formal.SHIGURE.Part6.RepairObservation.Linear.SectionCases
import Formal.SHIGURE.Part6.RepairObservation.Linear.SectionFactor
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionCases
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionCoordinates
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionFailure
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionPair
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionRepair
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionSolver
import Formal.SHIGURE.Part6.RepairObservation.Restore.PhysicalNumerical
import Formal.SHIGURE.Part6.RepairObservation.Restore.PhysicalSection
import Formal.SHIGURE.Part6.RepairObservation.Restore.PhysicalZero
import Formal.SHIGURE.Part6.RepairObservation.Restore.PrimitiveDecision
import Formal.SHIGURE.Part6.RepairObservation.Restore.ZeroPlans

/-! # Kernel audit for a fixed linear section and actual decision procedures -/

namespace SHIGURE.AxiomAudit.Part6UniformCorrection

/-- A single right inverse on the image is enough in Theorem 21.4. -/
theorem check_section {k V H Y : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y] (E : Correction k V H Y) :
    ∃ σ : E.D.range →ₗ[k] H, E.D.rangeRestrict.comp σ = LinearMap.id ∧
      ∀ v, E.Valid v (Correction.sectionOutput E.D σ (E.rhs v)) :=
  ⟨_, Correction.rangeRestrict_comp_imageSection E.D,
    E.valid_sectionOutput _ (Correction.rangeRestrict_comp_imageSection E.D)⟩

/-- The Boolean branch can fail even with finite one-dimensional coordinates. -/
theorem check_rejection (k : Type) [Field k] [DecidableEq k] :
    let A := LinearEquiv.refl k (Fin 1 → k)
    let E : Correction k (Fin 1 → k) (Fin 1 → k) (Fin 1 → k) := ⟨0, LinearMap.id, 0⟩
    ∃ x u, E.solveDecisionInCoordinates A A A A 0 0 (fun i : Empty => i.elim) []
      (fun i => i.elim) = .inl (x, u) :=
  Correction.DecisionExample.rejection k

#shigure_assert_standard_axioms_of [
  SHIGURE.Query.empty_image_no_extension,
  SHIGURE.Query.empty_corrections_total,
  SHIGURE.Correction.ScopeExamples.constant_failure_varying_rhs,
  SHIGURE.Correction.ScopeExamples.decision_only,
  SHIGURE.Correction.ScopeExamples.decision_fails,
  SHIGURE.Query.selects_iff_total,
  SHIGURE.Query.equation_decision_iff,
  SHIGURE.Query.equation_numerical_iff,
  SHIGURE.Correction.decision_iff_total,
  SHIGURE.Correction.total_numerical_iff,
  SHIGURE.Correction.imageSection,
  SHIGURE.Correction.rangeRestrict_comp_imageSection,
  SHIGURE.Correction.sectionOutput,
  SHIGURE.Correction.sectionOutput_of_mem,
  SHIGURE.Correction.sectionOutput_eq_none_iff,
  SHIGURE.Correction.apply_section,
  SHIGURE.Correction.valid_sectionOutput,
  SHIGURE.Correction.SectionExample.projection,
  SHIGURE.Correction.SectionExample.projection_valid,
  SHIGURE.Correction.SectionExample.distinct_sections,
  SHIGURE.Correction.SectionExample.valid_non_linear,
  SHIGURE.Correction.SectionExample.zero_differential,
  SHIGURE.Correction.SectionExample.scalar_output,
  SHIGURE.Correction.sufficient_sectionOutput,
  SHIGURE.Correction.numerical_iff_section_decoder,
  SHIGURE.Correction.exists_uniform_section,
  SHIGURE.Correction.DecisionExample.immediate,
  SHIGURE.Correction.DecisionExample.rejection,
  SHIGURE.Correction.solveDecisionInCoordinates_optimal,
  SHIGURE.Correction.solveDecisionInCoordinates_minimum,
  SHIGURE.Ariadne.InputFamily.rejected_decision_pair,
  SHIGURE.Ariadne.InputFamily.rejected_decision_no_rule,
  SHIGURE.Correction.solveDecisionInCoordinates_failure,
  SHIGURE.Ariadne.InputFamily.generated_decision_runs,
  SHIGURE.Ariadne.InputFamily.generated_decision_optimal,
  SHIGURE.Correction.solveDecisionInCoordinates,
  SHIGURE.Correction.solveDecisionInCoordinates_inr_iff,
  SHIGURE.Correction.solveDecisionInCoordinates_inl_iff,
  SHIGURE.Correction.solveDecisionInCoordinates_runs,
  SHIGURE.Correction.represented_numerical_runs,
  SHIGURE.Correction.represented_numerical_optimal,
  SHIGURE.Correction.represented_numerical_failure,
  SHIGURE.Ariadne.InputFamily.valid_some_iff_repair,
  SHIGURE.Ariadne.InputFamily.uniform_repair_decoder,
  SHIGURE.Ariadne.InputFamily.findSolvableInCoordinates_none_iff,
  SHIGURE.Ariadne.InputFamily.actual_impossible_zero,
  SHIGURE.Ariadne.Network.Primitives.native_decision_optimal,
  SHIGURE.Ariadne.Network.Primitives.native_decision_failure,
  SHIGURE.Correction.findSolvableInCoordinates,
  SHIGURE.Correction.known_coordinates_none_iff,
  SHIGURE.Correction.findSolvableInCoordinates_some,
  SHIGURE.Correction.findSolvableInCoordinates_none_iff,
  SHIGURE.Correction.findSolvableInCoordinates_zero
]

end SHIGURE.AxiomAudit.Part6UniformCorrection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6UniformCorrection
