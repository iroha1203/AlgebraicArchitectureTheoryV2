import Formal.SHIGURE.Part4.DeformationsObstructions.ChartChange
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordTest

/-! # The coefficient comparison at the negation loop (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
namespace Test
open SquareZero

/-- Actual reduction on the diagram with the two signed edges. -/
def reduction : Core.Change (signs.extend (ZMod 4)) (signs.extend (ZMod 2)) :=
  Core.Change.ofLinear signs modTwo.toLinearMap

/-- The transported infinitesimal reduces to zero. -/
theorem transported_zero :
    reduction.atVertex () ((signs.extend (ZMod 4)).carry forward (two.val ⊗ₜ[ℤ] (1 : ℤ))) = 0 := by
  rw [reduction.carry]
  have h : reduction.atVertex () (two.val ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
    change modTwo two.val ⊗ₜ[ℤ] (1 : ℤ) = 0
    rw [show modTwo two.val = 0 from two.property,zero_tmul]
  rw [h,map_zero]

/-- Transport does not erase a lift of one. -/
theorem transported_ne :
    reduction.atVertex () ((signs.extend (ZMod 4)).carry forward
      ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) ≠ 0 := by
  rw [reduction.carry,ne_eq,LinearEquiv.map_eq_zero_iff]
  exact visible

end Test

end SHIGURE.AffineReduction
