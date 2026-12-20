import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Basic

/-! # Change of coefficients in the primitive tests of Section 20.3

The operations on coefficients are evaluated before testing for zero,
for invertibility, or for equality of composites.

## Implementation notes

Use the ordinary multivariate polynomial evaluation and substitution
maps, so their induction principles implement the arithmetic part of the
rule syntax. Matrix multiplication handles the two inverse equations of
a fixed identification as well as comparisons of different sizes.
-/

namespace SHIGURE.Query.CoefficientTests

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Constants and parameters are both transported. The residual may
involve any finite expression in any set of variables. -/
theorem evaluate {I : Type*} (x : I → R) (p : MvPolynomial I R) :
    eval (f ∘ x) (MvPolynomial.map f p) = f (eval x p) :=
  (eval_map f _ _).trans (eval₂_comp f x p).symm

/-- Section 20.3. A vanishing residual after a simultaneous substitution
still vanishes after mapping the coefficient and parameter leaves. -/
theorem substitute {I J : Type*} (x : I → R) (r : J → MvPolynomial I R)
    (p : MvPolynomial J R) (h : eval x (aeval r p) = 0) :
    eval (fun j => eval (f ∘ x) (MvPolynomial.map f (r j))) (MvPolynomial.map f p) = 0 := by
  have e : eval x (aeval r p) = eval (fun j => eval x (r j)) p :=
    comp_aeval_apply r (aeval x) p
  rw [e] at h
  simp only [evaluate]
  exact (evaluate f (fun j => eval x (r j)) p).trans ((congrArg f h).trans (map_zero f))

/-- Section 20.3. Explicit inverse variables, in either order, are
carried along with the unit value. -/
theorem unit {I : Type*} (x : I → R) (p : MvPolynomial I R)
    (t : R) (h : t * eval x p = 1) :
    f t * eval (f ∘ x) (MvPolynomial.map f p) = 1 ∧
      eval (f ∘ x) (MvPolynomial.map f p) * f t = 1 := by
  rw [evaluate, mul_comm (f (eval x p)), ← map_mul, h, map_one]
  exact ⟨rfl, rfl⟩

/-- Both inverse equations for a fixed identification, including
rectangular presentations with separately indexed frames. -/
theorem inverse {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (g : Matrix I J R) (h : Matrix J I R) (left : g * h = 1) (right : h * g = 1) :
    g.map f * h.map f = 1 ∧ h.map f * g.map f = 1 := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, left, right]
  exact ⟨f.mapMatrix.map_one, f.mapMatrix.map_one⟩

/-- A primitive commutative square is still a square for the transported
comparison, without injectivity of the coefficient homomorphism. -/
theorem square {I J K L : Type*} [Fintype J] [Fintype K]
    (a : Matrix I J R) (b : Matrix J L R) (c : Matrix I K R) (d : Matrix K L R)
    (h : a * b = c * d) : a.map f * b.map f = c.map f * d.map f := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]

end SHIGURE.Query.CoefficientTests
