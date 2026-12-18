import Formal.SHIGURE.Part4.DeformationsObstructions.MultiArithmetic

/-! # The two top monomials of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]

/-- Multiplication of the two distinct parameters gives the fourth basis vector. -/
theorem two_product : two k 0 * two k 1 = pack₂ 0 0 0 (1 : k) := by
  change pack₂ 0 1 0 (0 : k) * pack₂ 0 0 1 0 = _
  simp only [pack₂_mul,zero_mul,mul_zero,one_mul,add_zero,zero_add]

/-- The product of three distinct parameters gives the eighth basis vector. -/
theorem three_product : three k 0 * three k 1 * three k 2 =
    pack₃ 0 0 0 0 0 0 0 (1 : k) := by
  change pack₃ 0 1 0 0 0 0 0 (0 : k) * pack₃ 0 0 1 0 0 0 0 0 * pack₃ 0 0 0 1 0 0 0 0 = _
  simp only [pack₃_mul,zero_mul,mul_zero,one_mul,add_zero,zero_add]

/-- The top monomial does not vanish over a nonzero ring, in any characteristic. -/
theorem two_ne [Nontrivial k] : two k 0 * two k 1 ≠ 0 := by
  rw [two_product]
  change pack₂ 0 0 0 (1 : k) ≠ pack₂ 0 0 0 0
  exact fun h => one_ne_zero (pack₂_eq.mp h).2.2.2

/-- The third-order term also survives over every nonzero ring. -/
theorem three_ne [Nontrivial k] : three k 0 * three k 1 * three k 2 ≠ 0 := by
  rw [three_product]
  change pack₃ 0 0 0 0 0 0 0 (1 : k) ≠ pack₃ 0 0 0 0 0 0 0 0
  exact fun h => one_ne_zero (pack₃_eq.mp h).2.2.2.2.2.2.2

end SHIGURE.Mixed
