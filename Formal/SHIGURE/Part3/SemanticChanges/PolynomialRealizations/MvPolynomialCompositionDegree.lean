import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Total-degree bounds for polynomial substitution

## Implementation notes

The estimate uses the finite support of each polynomial, so neither variable
type needs to be finite. Only variables actually occurring in the outer
polynomial require an inner degree bound. Constants and zero coefficient
rings are included; no degree equality or coefficient injectivity is used.
-/

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type*} [CommSemiring R] {I J : Type*}

/-- Proposition 7.9(4), polynomial API: substitution multiplies an outer degree
bound by a uniform bound on the variables occurring in the actual polynomial. -/
theorem totalDegree_bind_one_le (p : MvPolynomial I R)
    (θ : I → MvPolynomial J R) (d e : ℕ) (hp : p.totalDegree ≤ d)
    (hθ : ∀ i ∈ p.vars, (θ i).totalDegree ≤ e) :
    (MvPolynomial.bind₁ θ p).totalDegree ≤ d * e := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  calc
    (C (p.coeff m) * ∏ i ∈ m.support, θ i ^ m i).totalDegree ≤
        (C (p.coeff m) : MvPolynomial J R).totalDegree +
          (∏ i ∈ m.support, θ i ^ m i).totalDegree := totalDegree_mul _ _
    _ = (∏ i ∈ m.support, θ i ^ m i).totalDegree := by
      rw [totalDegree_C, zero_add]
    _ ≤ ∑ i ∈ m.support, (θ i ^ m i).totalDegree := totalDegree_finset_prod _ _
    _ ≤ ∑ i ∈ m.support, m i * e := by
      apply Finset.sum_le_sum
      intro i hi
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hθ i ((mem_vars i).2 ⟨m, hm, hi⟩)))
    _ = (m.sum fun _ n => n) * e := by
      rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ d * e := Nat.mul_le_mul_right e ((le_totalDegree hm).trans hp)

/-- A bound on every substituted coordinate is a convenient sufficient input
to the finite-support polynomial substitution estimate. -/
theorem totalDegree_bind_one_le_of_forall (p : MvPolynomial I R)
    (θ : I → MvPolynomial J R) (d e : ℕ) (hp : p.totalDegree ≤ d)
    (hθ : ∀ i, (θ i).totalDegree ≤ e) :
    (MvPolynomial.bind₁ θ p).totalDegree ≤ d * e :=
  totalDegree_bind_one_le p θ d e hp (fun i _ => hθ i)

end SHIGURE.PolynomialRealizations
