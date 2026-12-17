import Formal.SHIGURE.Part4.DeformationsObstructions.ThickVertexIso
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest

/-! # Actual vertex comparisons reducing to the identity -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t


namespace Test
open SquareZero

/-- The nonzero infinitesimal really gives a nonidentity comparison. -/
theorem changes_origin :
    ((vertexIso modTwo ℤ).symm ((1 : ℤ) ⊗ₜ[ℤ] two)).val 0 ≠ 0 := by
  rw [vertex_symm_apply,add_zero]
  exact invisible.2

/-- No comparison can send the origin to the unit translation. -/
theorem excludes_unit (e : Vertex modTwo ℤ) :
    e.val 0 ≠ ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ)) := by
  intro h
  apply visible
  rw [← h,e.property.2,map_zero]

end Test

end SHIGURE.AffineReduction
