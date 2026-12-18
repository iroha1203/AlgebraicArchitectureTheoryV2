import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderTaylor
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.AddTorsor.Defs

/-! # The prescribed first variation of Proposition 12.20

## Implementation notes

Put internal variables first in the sum so that sumToIter gives
polynomials over the specified base k[t]. The solution type tests
the original equations in the dual numbers. Defining it by a linear
equation would omit the comparison with these actual evaluations.
-/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type*} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

/-- The actual values of all the internal and prescribed coordinates. -/
def values (u : Z → k) : Z ⊕ T → RingAt k 2 :=
  Sum.elim (fun j => jet (z j) (u j)) (fun i => jet (t i) (τ i))

/-- The input point solves every equation in the given system. -/
def Solves : Prop := ∀ i, aeval (Sum.elim z t) (F i) = 0

/-- Internal coefficients solving all equations over the dual numbers
with the external variation fixed. -/
abbrev Solutions := {u : Z → k // ∀ i, aeval (values t z τ u) (F i) = 0}

/-- The columns of the Jacobian for internal variables. -/
def internal [Fintype Z] : (Z → k) →ₗ[k] J → k :=
  (Matrix.of fun i j => row (Sum.elim z t) (F i) (.inl j)).mulVecLin

/-- The columns of the Jacobian for prescribed variables. -/
def external [Fintype T] : (T → k) →ₗ[k] J → k :=
  (Matrix.of fun i j => row (Sum.elim z t) (F i) (.inr j)).mulVecLin

/-- The quotient tests whether the prescribed variation can be cancelled. -/
abbrev Coker [Fintype Z] := (J → k) ⧸ LinearMap.range (internal F t z)

/-- The class of the prescribed term in the internal cokernel. -/
def obstruction [Fintype Z] [Fintype T] : Coker F t z :=
  (LinearMap.range (internal F t z)).mkQ (external F t z τ)

/-- Vanishing means membership in the image of the internal differential. -/
theorem obstruction_zero_iff_mem [Fintype Z] [Fintype T] :
    obstruction F t z τ = 0 ↔ external F t z τ ∈ LinearMap.range (internal F t z) :=
  Submodule.Quotient.mk_eq_zero _

end SHIGURE.Request
