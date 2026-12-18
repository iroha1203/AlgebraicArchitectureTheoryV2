import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.AffineAlgebraPoints
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The affine line and the polynomial for one protocol transition -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory
variable {R : Type u} [CommRing R] (a : ℕ → R) (S : Type u) [CommRing S] [Algebra R S]

open Polynomial

/-- The relative affine line for a terminal variable. -/
def line (R : Type u) [CommRing R] := specOver (k := R) R[X]

/-- The evaluation bijection for the single free coordinate. -/
def evaluate : (R[X] →ₐ[R] S) ≃ S where
  toFun f := f X
  invFun := aeval
  left_inv f := by
    ext
    exact aeval_X _
  right_inv t := aeval_X _

/-- Read the terminal coordinate on an affine test scheme. -/
def value : (specOver (k := R) S ⟶ line R) ≃ S :=
  (affineAlgebraPointEquiv (R := R) R[X] S).trans (evaluate S)

/-- The value of a point specified by an algebra map is the image of X. -/
theorem value_specOverMap (f : R[X] →ₐ[R] S) :
    value S (specOverMap f) = f X := by
  change evaluate S (affineAlgebraPointEquiv _ _ (specOverMap f)) = _
  rw [affineAlgebraPointEquiv_specOverMap]
  rfl

/-- Changing coefficients transports the same terminal coordinate. -/
theorem value_natural {T : Type u} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (p : specOver (k := R) S ⟶ line R) :
    value T (specOverMap g ≫ p) = g (value S p) := by
  change evaluate T (affineAlgebraPointEquiv _ _ (_ ≫ p)) = _
  rw [affineAlgebraPointEquiv_precomp]
  rfl

/-- Pullback of the previous coordinate along the transition. -/
def stepMap (n : ℕ) : R[X] →ₐ[R] R[X] :=
  aeval (2 * X + C (a n))

/-- The affine transition from stage n+1 to stage n. -/
def step (n : ℕ) : line R ⟶ line R := specOverMap (stepMap a n)

/-- On arbitrary algebra points the transition has the prescribed formula. -/
theorem step_value (n : ℕ) (p : specOver (k := R) S ⟶ line R) :
    value S (p ≫ step a n) = 2 * value S p + algebraMap R S (a n) := by
  obtain ⟨f,rfl⟩ := (affineAlgebraPointEquiv (R := R) R[X] S).symm.surjective p
  rw [affineAlgebraPointEquiv_symm,value_natural]
  change (f ((affineAlgebraPointEquiv (R := R) R[X] R[X] (specOverMap (stepMap a n))) X)) =
    2 * (affineAlgebraPointEquiv (R := R) R[X] S (specOverMap f)) X + _
  rw [affineAlgebraPointEquiv_specOverMap,affineAlgebraPointEquiv_specOverMap,
    stepMap,aeval_X,map_add,map_mul,map_ofNat]
  rw [show f (C (a n)) = algebraMap R S (a n) from f.commutes (a n)]

end SHIGURE.Protocol
