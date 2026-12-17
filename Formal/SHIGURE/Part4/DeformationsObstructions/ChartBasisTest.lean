import Formal.SHIGURE.Part4.DeformationsObstructions.ChartWrite
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest

/-! # A coordinate erased by reduction in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
namespace Test
open SquareZero

/-- The nonzero infinitesimal is detected in a basis, although its
reduction has all coordinates zero. -/
theorem erased :
    let x := two.val ⊗ₜ[ℤ] (1 : ℤ)
    (∃ i, Chart.read ℤ ℤ (ZMod 4) x i ≠ 0) ∧
      ∀ i, modTwo (Chart.read ℤ ℤ (ZMod 4) x i) = 0 := by
  dsimp only
  constructor
  · by_contra! e
    exact invisible.2 (by rw [insert_pure]; exact (Chart.read_zero_iff ℤ ℤ _).mp e)
  · intro i
    change modTwo.toLinearMap _ = 0
    rw [← Chart.read_map]
    exact (Chart.read_zero_iff ℤ ℤ _).mpr
      (by rw [LinearMap.rTensor_tmul,show modTwo.toLinearMap two.val = 0 from two.property,
        zero_tmul]) i

end Test

end SHIGURE.AffineReduction
