import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceClass
import Mathlib.GroupTheory.OrderOfElement

/-! # The order of the specified quotient element in (13.5) -/

noncomputable section
namespace SHIGURE.Alternating


/-- The triple is the image of the integer −1 from the first open. -/
theorem triple : (3 : ℕ) • difference.val 0 = fromTwo (-1) := by
  rw [initial, nsmul_eq_mul, Nat.cast_ofNat, mul_neg, map_neg, map_one]
  rw [← map_ofNat fromThree 3,← map_mul,three_unit,map_one]

/-- Three copies cancel in the actual quotient. -/
theorem killed : (3 : ℕ) • marked = 0 := by
  change (3 : ℕ) • project _ = 0
  rw [← map_nsmul,triple,project_zero]
  exact ⟨_,rfl⟩

/-- The nonzero class has exact additive order three. -/
theorem order : addOrderOf marked = 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact addOrderOf_eq_prime killed nonzero

end SHIGURE.Alternating
