import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Explicit elementary operations for (21.12)

## Implementation notes

Multiplying the top rows by the inverse pivot and clearing the bottom rows
can be combined into one invertible block matrix. A triangular change of
columns then leaves the Schur complement. We use the adjugate construction
of the inverse, with its specialization law on the distinguished open.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {I : Type*} {N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
  (P : Matrix n n R) (Q : Matrix n N R) (B : Matrix I n R) (S : Matrix I N R)

/-- Proposition 21.13 uses only the inverse of the chosen determinant
and the polynomial adjugate in every entry of the inverse block. -/
theorem inverse_formula (h : IsUnit P.det) :
    P⁻¹ = (↑h.unit⁻¹ : R) • P.adjugate :=
  P.nonsing_inv_apply h

/-- On the pivot open the formula for the inverse specializes under all
coefficient maps, including maps to residue fields. -/
theorem map_inverse (h : IsUnit P.det) {T : Type*} [CommRing T] (φ : R →+* T) :
    (P⁻¹).map φ = (P.map φ)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, P.nonsing_inv_mul h]
  ext i j
  simp [Matrix.one_apply]

/-- The invertible row change that normalizes P and kills the lower
left block in equation (21.12). -/
def rowOp : Matrix (n ⊕ I) (n ⊕ I) R := fromBlocks P⁻¹ 0 (-(B * P⁻¹)) 1

/-- The invertible column change that kills the upper right block. -/
def colOp : Matrix (n ⊕ N) (n ⊕ N) R := fromBlocks 1 (-(P⁻¹ * Q)) 0 1

/-- The row operation is invertible on the chosen determinant open. -/
theorem rowOp_unit (h : IsUnit P.det) : IsUnit (rowOp P B) :=
  isUnit_fromBlocks_zero₁₂.mpr
    ⟨isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr h), isUnit_one⟩

/-- The change of columns has identity diagonal and is always invertible. -/
theorem colOp_unit : IsUnit (colOp P Q) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩

/-- Equation (21.12) as an equality after the specified invertible operations. -/
theorem reduce_blocks (h : IsUnit P.det) :
    rowOp P B * fromBlocks P Q B S * colOp P Q =
      fromBlocks 1 0 0 (S - B * P⁻¹ * Q) := by
  have e : rowOp P B * fromBlocks P Q B S =
      fromBlocks 1 (P⁻¹ * Q) 0 (S - B * P⁻¹ * Q) := by
    simp [rowOp, fromBlocks_multiply, P.nonsing_inv_mul h,
      P.nonsing_inv_mul_cancel_right B h, sub_eq_add_neg, add_comm]
  rw [e]
  simp [colOp, fromBlocks_multiply]

end SHIGURE.RepairCharts
