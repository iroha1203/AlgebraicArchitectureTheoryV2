import Formal.SHIGURE.Part7.FiniteDetermination.RepairExamples

/-! # Checks of the stabilizer and separating rows in Theorem 23.2

## Implementation notes

Keep all four vertices and both edges of the original example. Distinguish
the two tests on a row even when the matrix has zero differential. In this
case every row annihilates the matrix and only some separate a unit demand.
-/

namespace SHIGURE.RepairMatrices.Test

open Matrix

variable (K : Type*) [Field K]

local notation "N" => network K

/-- Of two valid label vectors, only the isolated translation fixes the correction.
The other one moves the permitted edge, although it respects the forbidden edge. -/
theorem stabilizer_tests :
    ![0, 0, 1, 0] ∈ (N).stabilizer ∧ ![1, 1, 0, 0] ∈ (N).labels ∧
    ![1, 1, 0, 0] ∉ (N).stabilizer := by
  refine ⟨(isolated K).1, equal_ends K, fun h => ?_⟩
  have bad := congrFun (((N).mem_stabilizer _).mp h).2 1
  simp [network, mulVec, dotProduct, Fin.sum_univ_four] at bad

variable [DecidableEq K]

/-- The computed row separates the unit demand. The zero row fails to separate
that demand, and no row can separate the soluble demand on this same network. -/
theorem row_tests :
    (∃ ψ, (N).run 1 = .inr ψ ∧ ψ ᵥ* (N).D = 0 ∧ ψ ⬝ᵥ 1 ≠ 0) ∧
    (0 : Fin 1 → K) ᵥ* (N).D = 0 ∧
    ¬ ((0 : Fin 1 → K) ᵥ* (N).D = 0 ∧ (0 : Fin 1 → K) ⬝ᵥ 1 ≠ 0) ∧
    ¬ ∃ ψ, ψ ᵥ* (N).D = 0 ∧ ψ ⬝ᵥ 0 ≠ 0 := by
  refine ⟨(computed_demands K).2, by simp, ?_, ?_⟩
  · simp
  · simp

end SHIGURE.RepairMatrices.Test
