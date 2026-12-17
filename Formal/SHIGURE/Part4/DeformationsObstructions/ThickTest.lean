import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareExamples

/-! # The vertex translation kernel for the extension modulo four -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t


namespace Test
open SquareZero

/-- The reduction used here is genuinely square-zero. -/
theorem square : RingHom.ker modTwo ^ 2 = ⊥ := four_square

/-- The nontrivial infinitesimal in this extension. -/
def two : Kernel modTwo := ⟨2, by change modTwo 2 = 0; decide⟩

/-- A nonzero change of translation can have zero reduction. -/
theorem invisible :
    let h := insert modTwo ℤ ((1 : ℤ) ⊗ₜ[ℤ] two)
    reduce modTwo ℤ h = 0 ∧ h ≠ 0 := by
  dsimp only
  rw [insert_pure,reduce_pure,show modTwo two.val = 0 from two.property,zero_tmul]
  refine ⟨rfl,fun e => ?_⟩
  have h := congrArg (TensorProduct.rid ℤ (ZMod 4)) e
  rw [rid_tmul,one_smul,map_zero] at h
  exact (by decide : two.val ≠ 0) h

/-- A unit translation changes the reduced operation. -/
theorem visible : reduce modTwo ℤ ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := by
  intro e
  have h := congrArg (TensorProduct.rid ℤ (ZMod 2)) e
  rw [reduce_pure,map_one,rid_tmul,one_smul,map_zero] at h
  exact one_ne_zero h

end Test

end SHIGURE.AffineReduction
