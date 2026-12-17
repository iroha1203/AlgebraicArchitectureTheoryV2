import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFace
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCellTest

/-! # Face comparisons on the two loops -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test

/-- The extended identity and negation commute on the entire vertex space. -/
theorem agree : (signs.extend ℤ).Aligned (compareWith backward) := by
  intro i
  apply LinearEquiv.ext
  intro a
  change (LinearEquiv.neg ℤ (M := ℤ)).baseChange ℤ ℤ ℤ ℤ
      ((LinearEquiv.refl ℤ ℤ).baseChange ℤ ℤ ℤ ℤ a) =
    (LinearEquiv.refl ℤ ℤ).baseChange ℤ ℤ ℤ ℤ
      ((LinearEquiv.neg ℤ (M := ℤ)).baseChange ℤ ℤ ℤ ℤ a)
  have e (b : ℤ ⊗[ℤ] ℤ) : (LinearEquiv.refl ℤ ℤ).baseChange ℤ ℤ ℤ ℤ b = b := by
    induction b with
    | zero => exact map_zero _
    | tmul => rfl
    | add b c hb hc => rw [map_add,hb,hc]
  rw [e,e]

/-- The difference of origin values supplies the required comparison. -/
theorem law_with :
    signs.Law (compareWith backward) ℤ
      (fun _ => signs.word ℤ maps backward 0 - signs.word ℤ maps forward 0) maps := by
  rw [signs.law_iff _ _ agree]
  funext i
  exact sub_eq_zero.mpr (sub_add_cancel _ _)

/-- With zero comparison the same two actual composites disagree. -/
theorem law_without : ¬ signs.Law (compareWith backward) ℤ 0 maps := by
  intro h
  apply distinct
  apply AffineMap.ext
  intro a
  exact (zero_add _).symm.trans (h () a)

end Test

end SHIGURE.AffineReduction
