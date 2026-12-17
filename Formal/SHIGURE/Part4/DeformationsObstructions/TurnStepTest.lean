import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepRead

/-! # The single closing step in the four-vertex example -/

noncomputable section
namespace SHIGURE.Rotation
variable {m : ℕ}

namespace Test

/-- Traversing only identity-labelled edges leaves every starting operation intact. -/
theorem flat (p : rotations m) : (step m ^ 0) * p.val = p.val := by
  rw [pow_zero,one_mul]

/-- One closing step rules out every possible starting operation, for all m ≥ 2. -/
theorem twisted (hm : 2 ≤ m) (p : rotations m) : step m * p.val ≠ p.val :=
  fun h => step_ne_one hm (mul_right_cancel (h.trans (one_mul _).symm))

/-- A full turn preserves a starting operation even at a composite modulus. -/
theorem four (p : rotations 4) : (step 4 ^ 4) * p.val = p.val := by
  rw [full,one_mul]

end Test

end SHIGURE.Rotation
