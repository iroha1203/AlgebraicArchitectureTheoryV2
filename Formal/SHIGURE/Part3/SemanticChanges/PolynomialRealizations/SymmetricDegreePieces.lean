import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricPowerFunctor
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # Canonical symmetric tensors inside the actual symmetric algebra

Finite degrees use a universe lift of `Fin n`, since mathlib's tensor index
and coefficient ring share a universe. The degree piece is a submodule of
the existing symmetric algebra, without a basis or a polynomial chart.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The actual degree-n symmetric tensor quotient, with a compatible index universe. -/
abbrev SymmetricDegree (n : ℕ) := SymmetricPower R (ULift.{u} (Fin n)) M

/-- Multiply the images of all factors in the existing symmetric algebra. -/
def symPowerToAlgebra (n : ℕ) : SymmetricDegree R M n →ₗ[R] SymmetricAlgebra R M :=
  symPowerLift
    ((MultilinearMap.mkPiAlgebra R (ULift.{u} (Fin n)) (SymmetricAlgebra R M)).compLinearMap
      (fun _ => SymmetricAlgebra.ι R M))
    (fun e x => Equiv.prod_comp e (fun i => SymmetricAlgebra.ι R M (x i)))

/-- The canonical map retains the product of every original tuple of module elements. -/
@[simp] theorem symPowerToAlgebra_tprod (n : ℕ) (x : ULift.{u} (Fin n) → M) :
    symPowerToAlgebra R M n (SymmetricPower.tprod R x) =
      ∏ i, SymmetricAlgebra.ι R M (x i) :=
  symPowerLift_tprod _ _ x

/-- The intrinsic degree piece is the canonical image in the existing symmetric algebra. -/
def intrinsicDegreePiece (n : ℕ) : Submodule R (SymmetricAlgebra R M) :=
  LinearMap.range (symPowerToAlgebra R M n)

end SHIGURE.PolynomialRealizations
