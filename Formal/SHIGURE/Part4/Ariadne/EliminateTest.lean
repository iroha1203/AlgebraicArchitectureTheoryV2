import Formal.SHIGURE.Part4.Ariadne.EliminateImage
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Field.Basic

/-! # A rectangular system with an inconsistent last row in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Eliminate
variable (k : Type*) [Field k] [DecidableEq k]

/-- Theorem 11.7, step 5. The first row fixes the primitive and the
zero row does not change it, even on inconsistent inputs. -/
theorem rectangular (x y : k) :
    solve (LinearMap.inl k k k) [1] [LinearMap.fst k k k, LinearMap.snd k k k] (x, y) = x := by
  simp [solve, advance, pick, pivot, errorRow, residual]

/-- Theorem 11.7, step 5. The second equation still has to be tested.
The image test accepts exactly the consistent right hand sides. -/
theorem rectangular_image (x y : k) :
    inImage (LinearMap.inl k k k) [1] [LinearMap.fst k k k, LinearMap.snd k k k] (x, y) =
      true ↔ y = 0 := by
  simp [inImage, rectangular, eq_comm]

end SHIGURE.Ariadne.Eliminate
