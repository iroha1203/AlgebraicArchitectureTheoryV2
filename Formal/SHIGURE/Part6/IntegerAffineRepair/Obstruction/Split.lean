import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Quotient
import Mathlib.Algebra.DirectSum.Module

/-! # Direct sum form of the finite obstruction decomposition

Theorem 21.25, the direct sums in (21.17).

## Implementation notes

The product of the two finite blocks is the binary direct sum of
integer modules. Inside both blocks the finite product coordinates of
the algorithm are converted to `DirectSum` by the finite index equivalence.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith DirectSum
variable {p q : ℕ} (D : Mat ℤ q p)

/-- The finite cyclic summands and free integer summands of (21.17). -/
abbrev DirectGamma :=
  (⨁ i : Fin (rank D), ZMod (modulus D i)) × (⨁ _ : Fin (q - rank D), ℤ)

/-- Conversion from the direct sums to the finite product coordinates. -/
def productEquiv : DirectGamma D ≃ₗ[ℤ] Gamma D :=
  (DirectSum.linearEquivFunOnFintype ℤ _ (fun i => ZMod (modulus D i))).prodCongr
    (DirectSum.linearEquivFunOnFintype ℤ _ (fun _ : Fin (q - rank D) => ℤ))

/-- Theorem 21.25 in direct sum notation. -/
def directSumEquiv : Cokernel D ≃ₗ[ℤ] DirectGamma D :=
  (cokernelEquiv D).trans (productEquiv D).symm

/-- On quotient classes the direct sum equivalence uses the same
residues and free entries of the transformed right-hand side. -/
theorem directSumEquiv_mk (b : Fin q → ℤ) :
    productEquiv D (directSumEquiv D (Submodule.Quotient.mk b)) = omega D b :=
  (productEquiv D).apply_symm_apply (omega D b)

end SHIGURE.IntegerAffineRepair.Obstruction
