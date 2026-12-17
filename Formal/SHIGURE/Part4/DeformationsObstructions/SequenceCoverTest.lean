import Formal.SHIGURE.Part4.DeformationsObstructions.SequencePoints

/-! # The overlap excludes precisely the two distinguished points among 2, 3, 5 -/

noncomputable section
namespace SHIGURE.Alternating


namespace Test

/-- A prime away from both denominators gives a genuine common point. -/
theorem shared : (domain 2 ∩ domain 3).Nonempty := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [meet]
  exact ⟨point 5,at_five⟩

/-- Neither excluded point is a point of the overlap. -/
theorem excluded : point 2 ∉ domain 6 ∧ point 3 ∉ domain 6 := by
  rw [← meet]
  exact ⟨fun h => at_two.1 h.1,fun h => at_three.2 h.2⟩

end Test

end SHIGURE.Alternating
