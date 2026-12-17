import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceChoices

/-! # A local lift and a mismatch on the principal cover -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

namespace Test

/-- There are simultaneous choices on both members. -/
theorem available : Nonempty lifts.Choices := ⟨choices⟩

/-- Even the initial value of their difference fails to vanish. -/
theorem mismatch : lifts.difference choices edge ≠ 0 := by
  intro h
  have e := actual_gap
  rw [h,map_zero] at e
  have z : (difference.val 0).val = 0 := by rw [← e]; rfl
  rw [value] at z
  norm_num at z

end Test

end SHIGURE.Alternating
