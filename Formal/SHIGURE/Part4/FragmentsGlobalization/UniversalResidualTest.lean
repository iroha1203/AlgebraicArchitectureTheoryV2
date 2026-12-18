import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalCorrection

/-! # The zero and alternating lifting tests for the actual obstruction -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero

namespace Test
open CountableTower

/-- The zero family has trivial obstruction at the given point. -/
theorem zero_residual :
    atPoint G origin (reduce (fun _ => 0)) (onto (fun _ => 0)) = 0 := by
  apply (obstructionIso (fun _ => 0)).injective
  rw [specified,map_zero]
  exact zero_class ℤ

/-- The alternating family realizes the specified nonzero obstruction. -/
theorem nonzero_residual :
    atPoint G origin (reduce alternating) (onto alternating) ≠ 0 := by
  intro h
  have k := specified alternating
  rw [h,map_zero] at k
  exact alternating_class_ne_zero k.symm

end Test

end SHIGURE.Universal
