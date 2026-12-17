import Formal.SHIGURE.Part4.Ariadne.FreezeCharData
import Mathlib.Data.ZMod.Basic

/-! # The cyclic generator of the prescribed character values -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The value of a generator of the dual of a cyclic group. -/
def generator (n : ℕ) : AddCircle (1 : ℚ) := ↑(1 / (n : ℚ) : ℚ)

/-- The order of the generator is exactly the denominator. -/
theorem generator_order {n : ℕ} (hn : 0 < n) : addOrderOf (generator n) = n := by
  letI : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  simpa only [Nat.cast_one, mul_one, generator] using
    (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℚ)) hn (Nat.gcd_one_left n))

/-- A value killed by n determines a character of the cyclic group. -/
def cyclicMap (n : ℕ) (x : fractions n) : ZMod n →+ AddCircle (1 : ℚ) :=
  ZMod.lift n ⟨zmultiplesHom _ x.val, by
    change (n : ℤ) • x.val = 0
    rw [natCast_zsmul]
    exact x.property⟩

/-- Read a cyclic character on an integer representative. -/
theorem cyclicMap_int (n : ℕ) (x : fractions n) (j : ℤ) :
    cyclicMap n x j = j • x.val := ZMod.lift_coe _ _ _

/-- Every possible generator value is recovered. -/
theorem cyclicMap_one (n : ℕ) (x : fractions n) :
    cyclicMap n x 1 = x.val := by
  simpa only [Int.cast_one, one_zsmul] using cyclicMap_int n x 1

end SHIGURE.Ariadne.Freeze
