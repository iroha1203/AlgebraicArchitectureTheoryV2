import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Extent

/-! # Laurent units and the odd exponent in Example 20.11

## Implementation notes

The unit classification follows from additivity of the entire exponent
span. Taking the highest exponent of a proposed square of a unit then
forces twice an integer to equal one, independently of the coefficient.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open Finsupp LaurentPolynomial
variable {k : Type*} [Field k] {f : LaurentPolynomial k}

/-- The Laurent units are exactly the scalar monomials c tᵐ with c invertible. -/
theorem unit_iff : IsUnit f ↔ ∃ c : kˣ, ∃ m : ℤ, f = C (c : k) * T m := by
  constructor
  · intro hu
    obtain ⟨m,hm⟩ := (extent_zero_iff hu.ne_zero).mp (extent_unit hu)
    obtain ⟨c,hc,he⟩ := support_eq_singleton'.mp hm
    refine ⟨Units.mk0 c hc, m, ?_⟩
    rw [Units.val_mk0, ← single_eq_C_mul_T]
    exact he
  · rintro ⟨c,m,rfl⟩
    exact (c.isUnit.map C).mul (isUnit_T _)

/-- A unit square cannot be the Laurent coordinate. The contradiction is
the required integer equation 2m = 1. -/
theorem unit_square_ne (hu : IsUnit f) : f ^ 2 ≠ T 1 := by
  obtain ⟨c,m,rfl⟩ := unit_iff.mp hu
  intro he
  rw [mul_pow, ← map_pow, T_pow] at he
  have h := congrArg degree he
  rw [degree_C_mul_T _ _ (pow_ne_zero _ c.ne_zero), degree_T] at h
  have hh : (2 : ℤ) * m = 1 := WithBot.coe_injective h
  omega

end SHIGURE.Query.Geometric
