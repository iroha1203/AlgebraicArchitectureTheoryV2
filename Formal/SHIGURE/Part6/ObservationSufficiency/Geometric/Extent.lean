import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Laurent

/-! # Additivity of the exponent span in Example 20.11

## Implementation notes

Subtract the lowest exponent from the highest to obtain a nonnegative
integer. Additivity together with the support of the constant one forces
both a unit and its inverse to have just one exponent.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open Finsupp LaurentPolynomial
variable {k : Type*} [Field k] {f g : LaurentPolynomial k}

/-- Difference of the largest and smallest exponents of a nonzero Laurent polynomial. -/
def extent (f : LaurentPolynomial k) (hf : f ≠ 0) : ℤ := high f hf - low f hf

/-- The difference of the extreme exponents is nonnegative. -/
theorem extent_nonneg (hf : f ≠ 0) : 0 ≤ extent f hf :=
  sub_nonneg.mpr (bounds hf (low_mem hf)).2

/-- The exponent span is additive on nonzero products. -/
theorem extent_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    extent (f * g) (mul_ne_zero hf hg) = extent f hf + extent g hg := by
  rw [extent, extent, extent, high_mul hf hg, low_mul hf hg]
  omega

/-- Vanishing span forces a singleton support. -/
theorem extent_zero_iff (hf : f ≠ 0) :
    extent f hf = 0 ↔ ∃ m : ℤ, f.support = {m} := by
  constructor
  · intro he
    refine ⟨low f hf, Finset.ext fun i => ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨hl,hh⟩ := bounds hf hi
      unfold extent at he
      omega
    · rintro rfl
      exact low_mem hf
  · rintro ⟨m,hm⟩
    have hl := low_mem hf
    have hh := high_mem hf
    rw [hm, Finset.mem_singleton] at hl hh
    rw [extent, hl, hh, sub_self]

/-- If the product is one, both nonnegative spans have to vanish. -/
theorem extent_unit (hf : IsUnit f) : extent f hf.ne_zero = 0 := by
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp hf
  have hn : g ≠ 0 := by
    intro h
    simp [h] at hg
  have he : extent (f * g) (mul_ne_zero hf.ne_zero hn) = 0 := by
    apply (extent_zero_iff _).mpr
    refine ⟨0, ?_⟩
    rw [hg]
    simpa using support_C_mul_T_of_ne_zero (one_ne_zero : (1 : k) ≠ 0) 0
  rw [extent_mul hf.ne_zero hn] at he
  have := extent_nonneg hf.ne_zero
  have := extent_nonneg hn
  omega

end SHIGURE.Query.Geometric
