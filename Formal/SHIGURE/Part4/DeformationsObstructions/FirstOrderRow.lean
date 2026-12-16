import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rows of the Jacobian at an affine point (Theorem 12.4)

Each row lives in the coordinate space over the base field. Keeping the
entire family as an ordinary matrix allows the number of rows to change
when an equation is repeated or replaced.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial
variable {k ι J : Type*} [CommRing k] (x : ι → k)

/-- The coefficients of the first variation of a single polynomial. -/
def row (p : MvPolynomial ι k) : ι → k := fun j => aeval x (pderiv j p)

/-- The ordinary matrix of partial derivatives evaluated at the original point. -/
def jacobian (f : J → MvPolynomial ι k) : Matrix J ι k := Matrix.of fun i => row x (f i)

/-- Matrix multiplication uses the same order as directional differentiation. -/
theorem jacobian_apply [Fintype ι] (f : J → MvPolynomial ι k) (v : ι → k) (i : J) :
    (jacobian x f).mulVec v i = row x (f i) ⬝ᵥ v := rfl

/-- Constants contribute no linear terms. -/
theorem row_C (a : k) : row x (C a) = 0 := by
  ext
  simp [row]

/-- A variable contributes its own coordinate. -/
theorem row_X [DecidableEq ι] (j : ι) : row x (X j) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i
    simp [row]
  · simp [row, pderiv_X_of_ne (Ne.symm h), h, Pi.single_eq_of_ne]

/-- Taking the linear term commutes with sums. -/
theorem row_add (p q : MvPolynomial ι k) : row x (p + q) = row x p + row x q := by
  ext
  simp only [row, map_add, Pi.add_apply]

/-- The product rule evaluated at the given point, in every characteristic. -/
theorem row_mul (p q : MvPolynomial ι k) :
    row x (p * q) = aeval x q • row x p + aeval x p • row x q := by
  funext i
  simp only [row, pderiv_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (aeval x (pderiv i p))]

/-- The linear part of a relation is unchanged when an equation among
vanishing generators is multiplied by a coefficient with value one. -/
theorem row_multiple {p : MvPolynomial ι k} (hp : aeval x p = 0) (a : MvPolynomial ι k) :
    row x (a * p) = aeval x a • row x p := by
  rw [row_mul, hp, zero_smul, zero_add]

end SHIGURE.FirstOrder
