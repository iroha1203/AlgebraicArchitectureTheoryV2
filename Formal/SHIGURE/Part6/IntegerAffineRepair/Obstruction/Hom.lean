import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Diagonal
import Mathlib.LinearAlgebra.Prod

/-! # The integral obstruction homomorphism

Theorem 21.25, equation (21.17).

## Implementation notes

Multiplication by the computed row matrix precedes every projection.
Residues are taken by the integer cast even for negative inputs. The
two additive computations give integer linear maps by restriction to
the canonical integer action.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p)

/-- The torsion part of (21.17) in the coordinates of the diagonalization. -/
def torsion : (Fin q → ℤ) →ₗ[ℤ] Residues D :=
  AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun b i => ((U D *ᵥ b) (pivot D i) : ZMod (modulus D i))) (by
      intro a b
      funext i
      simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add])

/-- Each residue reads the indicated coordinate of the transformed right-hand side. -/
theorem torsion_apply (b : Fin q → ℤ) (i) :
    torsion D b i = ((U D *ᵥ b) (pivot D i) : ZMod (modulus D i)) := rfl

/-- The free obstruction retains the full integer values in the zero rows. -/
def free : (Fin q → ℤ) →ₗ[ℤ] Fin (q - rank D) → ℤ :=
  AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun b => suffix (rank_le_rows D) (U D *ᵥ b)) (by
      intro a b
      exact congrArg (suffix (rank_le_rows D)) (Matrix.mulVec_add (U D) a b))

/-- A free coordinate is the corresponding row after the last pivot. -/
theorem free_apply (b : Fin q → ℤ) (i) :
    free D b i = (U D *ᵥ b) (trailing (rank_le_rows D) i) := rfl

/-- The map `ω_D` of (21.17), before passing to the quotient. -/
def omega : (Fin q → ℤ) →ₗ[ℤ] Gamma D := (torsion D).prod (free D)

/-- Full coordinate formula of (21.17) on an original right-hand side. -/
theorem omega_apply (b : Fin q → ℤ) :
    omega D b =
      (fun i => ((U D *ᵥ b) (pivot D i) : ZMod (modulus D i)),
        suffix (rank_le_rows D) (U D *ᵥ b)) := rfl

/-- The finite and the free tests are independent components of one obstruction. -/
theorem omega_zero_iff_parts (b : Fin q → ℤ) :
    omega D b = 0 ↔ torsion D b = 0 ∧ free D b = 0 :=
  Prod.ext_iff

end SHIGURE.IntegerAffineRepair.Obstruction
