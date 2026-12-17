import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDenominator
import Mathlib.Tactic.NormNum

/-! # The inverses used in Example 12.8 and Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Alternating


/-- The unit fraction inside the given localization. -/
def reciprocal (d : ℤ) [NeZero d] : away d :=
  ⟨1 / (d : ℚ),(mem_away d _).mpr ⟨1,1,by simp⟩⟩

/-- Multiplication by the denominator undoes this inverse. -/
theorem cancel (d : ℤ) [NeZero d] : (d : away d) * reciprocal d = 1 := by
  apply Subtype.ext
  change (d : ℚ) * (1 / (d : ℚ)) = 1
  rw [one_div,mul_inv_cancel₀ (Int.cast_ne_zero.mpr (NeZero.ne d))]

/-- The dyadic recursion can divide every entry by two. -/
theorem two_unit : (2 : away 2) * reciprocal 2 = 1 := by
  simpa using cancel 2

/-- The other local solution is periodic with denominator three. -/
theorem three_unit : (3 : away 3) * reciprocal 3 = 1 := by
  simpa using cancel 3

end SHIGURE.Alternating
