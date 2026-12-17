import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOverlap

/-! # Checking the oriented difference and its denominator -/

noncomputable section
namespace SHIGURE.Alternating


namespace Test

/-- The prescribed difference is present over the intersection. -/
theorem on_overlap : (-1 / 3 : ℚ) ∈ away 6 :=
  value ▸ (difference.val 0).property

/-- Reversing the order changes the rational number. -/
theorem wrong_sign : (difference.val 0).val ≠ 1 / 3 := by
  rw [value]
  norm_num

end Test

end SHIGURE.Alternating
