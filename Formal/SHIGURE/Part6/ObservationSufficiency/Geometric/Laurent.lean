import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support

/-! # Extreme exponents of Laurent products in Example 20.11

## Implementation notes

Use actual integer exponents in the finite support. Both ends of the sum
of two supports have unique decompositions. The corresponding coefficients
of the product are therefore nonzero by the monoid-algebra convolution
formula. Zero polynomials do not require a degree convention.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open Finsupp
open scoped Pointwise
variable {k : Type*} [Field k] {f g : LaurentPolynomial k}

/-- Smallest exponent with nonzero coefficient. -/
def low (f : LaurentPolynomial k) (hf : f ≠ 0) : ℤ :=
  f.support.min' (support_nonempty_iff.mpr hf)

/-- Largest exponent with nonzero coefficient. -/
def high (f : LaurentPolynomial k) (hf : f ≠ 0) : ℤ :=
  f.support.max' (support_nonempty_iff.mpr hf)

/-- The lowest coefficient is attained. -/
theorem low_mem (hf : f ≠ 0) : low f hf ∈ f.support := Finset.min'_mem _ _

/-- The highest coefficient is attained. -/
theorem high_mem (hf : f ≠ 0) : high f hf ∈ f.support := Finset.max'_mem _ _

/-- Every exponent lies between the extremes. -/
theorem bounds (hf : f ≠ 0) {i : ℤ} (hi : i ∈ f.support) :
    low f hf ≤ i ∧ i ≤ high f hf :=
  ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩

/-- Unique decompositions yield actual nonzero Laurent coefficients. -/
theorem product_mem {i j : ℤ} (hi : i ∈ f.support) (hj : j ∈ g.support)
    (hu : UniqueAdd f.support g.support i j) : i + j ∈ (f * g).support := by
  rw [mem_support_iff] at hi hj ⊢
  exact (AddMonoidAlgebra.mul_apply_add_eq_mul_of_uniqueAdd hu).trans_ne (mul_ne_zero hi hj)

/-- The lowest exponent of a product is the sum of the lowest exponents. -/
theorem low_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    low (f * g) (mul_ne_zero hf hg) = low f hf + low g hg := by
  apply le_antisymm
  · apply (bounds (mul_ne_zero hf hg) _).1
    apply product_mem (low_mem hf) (low_mem hg)
    intro i j hi hj h
    have := (bounds hf hi).1
    have := (bounds hg hj).1
    omega
  · obtain ⟨i,hi,j,hj,h⟩ := Finset.mem_add.mp
      (AddMonoidAlgebra.support_mul f g (low_mem (mul_ne_zero hf hg)))
    exact (add_le_add (bounds hf hi).1 (bounds hg hj).1).trans_eq h

/-- The highest exponent of a product is the sum of the highest exponents. -/
theorem high_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    high (f * g) (mul_ne_zero hf hg) = high f hf + high g hg := by
  apply le_antisymm
  · obtain ⟨i,hi,j,hj,h⟩ := Finset.mem_add.mp
      (AddMonoidAlgebra.support_mul f g (high_mem (mul_ne_zero hf hg)))
    exact h.symm.trans_le (add_le_add (bounds hf hi).2 (bounds hg hj).2)
  · apply (bounds (mul_ne_zero hf hg) _).2
    apply product_mem (high_mem hf) (high_mem hg)
    intro i j hi hj h
    have := (bounds hf hi).2
    have := (bounds hg hj).2
    omega

end SHIGURE.Query.Geometric
