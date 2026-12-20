import Formal.SHIGURE.Part6.RepairObservation.Effective.FiniteEvidence
import Formal.SHIGURE.Part6.RepairObservation.Linear.Diagonal
import Mathlib.LinearAlgebra.Pi

/-! # Both branches of the computed left kernel test

Section 21.2 on the diagonal differential of Example 21.7.

## Implementation notes

Use the ordinary ordered pair coordinates on each side. The two
right hand sides have the same second coordinate. Only the first
one lies in the image of the differential.
-/

namespace SHIGURE.Correction.Diagonal

variable (k : Type*) [Field k] (zero : ∀ x : k, Decidable (x = 0))
local notation "C" => LinearEquiv.symm (LinearEquiv.finTwoArrow k k)

/-- The common reading is soluble, even though there is a nonzero left kernel. -/
theorem computed_success :
    (problem k).computedDual C C zero (1, 1) = none :=
  ((problem k).computedDual_none_iff C C zero _).mpr (contrast k).1

/-- At unequal readings the returned row kills the diagonal and detects
the difference without supplying the difference functional to the scan. -/
theorem computed_failure :
    ∃ ψ, (problem k).computedDual C C zero (0, 1) = some ψ ∧
      ψ.comp (problem k).D = 0 ∧ ψ (0, 1) ≠ 0 := by
  obtain ⟨ψ, h, hz, hn⟩ :=
    ((problem k).impossible_iff_computed C C zero _).mp (contrast k).2.1
  rw [rhs] at hn
  exact ⟨ψ, h, hz, hn⟩

end SHIGURE.Correction.Diagonal
