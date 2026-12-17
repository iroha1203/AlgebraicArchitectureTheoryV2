import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReduces
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest

/-! # Actual affine reductions modulo two -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t


namespace Test
open SquareZero

/-- A translation with infinitesimal value reduces to the same linear operation. -/
theorem agrees : Reduces modTwo (LinearEquiv.refl ℤ ℤ)
    (realize _ _ (insert modTwo ℤ ((1 : ℤ) ⊗ₜ[ℤ] two))) (realize _ _ 0) := by
  rw [reduces_iff,realize_zero,realize_zero]
  exact invisible.1

/-- A unit change does not preserve that operation. -/
theorem fails : ¬ Reduces modTwo (LinearEquiv.refl ℤ ℤ)
    (realize _ _ ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) (realize _ _ 0) := by
  rw [reduces_iff,realize_zero,realize_zero]
  exact visible

end Test

end SHIGURE.AffineReduction
