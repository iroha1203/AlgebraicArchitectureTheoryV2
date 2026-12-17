import Formal.SHIGURE.Part4.Ariadne.EliminateData
import Mathlib.Algebra.Field.Basic

/-! # Scalar and singular tests of the elimination in Theorem 11.7, step 5 -/

namespace SHIGURE.Ariadne.Eliminate
variable (k : Type*) [Field k] [DecidableEq k]

/-- In dimension one, the unit column is a pivot for the identity map.
This uses exactly the zero test and field operations of step 5. -/
theorem unit_pivot :
    solve (LinearMap.id : k →ₗ[k] k) [1] [LinearMap.id] = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [solve, advance, pick, residual, pivot, errorRow]

/-- The same test on a zero column selects no pivot, as needed for a
singular internal map in Theorem 11.7. -/
theorem zero_column :
    solve (0 : k →ₗ[k] k) [1] [LinearMap.id] = 0 := by
  simp [solve, advance, pick]

/-- Even with a full source basis there is no solution for the nonzero
right hand side of the singular system. -/
theorem zero_inconsistent :
    (0 : k →ₗ[k] k) (solve (0 : k →ₗ[k] k) [1] [LinearMap.id] 1) ≠ 1 :=
  zero_ne_one

end SHIGURE.Ariadne.Eliminate
