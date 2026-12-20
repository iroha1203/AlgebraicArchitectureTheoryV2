import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Computed matrix of the field cokernel

Section 21.2 and Proposition 21.9, second and third stages.

## Implementation notes

The rows past the final pivot of the computed row transformation give
coordinates on the cokernel. All leading diagonal entries are one.
Consequently these trailing rows are the whole image test. The section
uses the inverse transformation and zero leading entries.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith
universe r
variable {K : Type r} [Field K] [DecidableEq K] {m n : ℕ} (A : Mat K m n)

/-- Rows of the computed transformation which correspond to zero equations. -/
def quotientMatrix : Mat K (m - (fieldForm A).diag.rank) m :=
  Matrix.of fun i => (fieldForm A).change.left.val (trailing (fieldForm A).diag.rows i)

/-- Transforming the right hand side and taking the trailing rows
is one ordinary matrix-vector multiplication. -/
theorem quotientMatrix_apply (b : Fin m → K) (i) :
    (quotientMatrix A *ᵥ b) i =
      (fieldForm A).rhs b (trailing (fieldForm A).diag.rows i) := rfl

/-- The computed cokernel vector is zero exactly when the original
equation has a solution over the field. -/
theorem quotientMatrix_zero_iff (b : Fin m → K) :
    quotientMatrix A *ᵥ b = 0 ↔ ∃ x, A *ᵥ x = b := by
  rw [(fieldForm A).exists_iff]
  constructor
  · intro h
    refine ⟨fun i => by rw [field_entry]; exact one_dvd _, ?_⟩
    intro i hi
    let j : Fin (m - (fieldForm A).diag.rank) :=
      ⟨i.val - (fieldForm A).diag.rank, by omega⟩
    have hj : trailing (fieldForm A).diag.rows j = i :=
      Fin.ext (Nat.add_sub_of_le hi)
    have hz := congrFun h j
    rw [quotientMatrix_apply, hj] at hz
    exact hz
  · intro h
    funext i
    exact h.2 (trailing (fieldForm A).diag.rows i) (by simp)

/-- The actual image is the kernel of the computed matrix. -/
theorem quotientMatrix_ker :
    LinearMap.ker (quotientMatrix A).mulVecLin = LinearMap.range A.mulVecLin := by
  ext b
  exact quotientMatrix_zero_iff A b

/-- An explicit preimage of any cokernel coordinate vector. -/
def liftQuotient (z : Fin (m - (fieldForm A).diag.rank) → K) : Fin m → K :=
  (fieldForm A).change.left.inv *ᵥ assemble (fieldForm A).diag.rows 0 z

/-- The preimage is a section of the computed matrix. -/
theorem quotientMatrix_lift (z) : quotientMatrix A *ᵥ liftQuotient A z = z := by
  change suffix (fieldForm A).diag.rows
    ((fieldForm A).change.left.val *ᵥ liftQuotient A z) = _
  rw [liftQuotient, Matrix.mulVec_mulVec, Units.val_inv, Matrix.one_mulVec, suffix_assemble]

/-- This section identifies the actual cokernel with the computed field coordinates. -/
def quotientEquiv :
    ((Fin m → K) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[K] (Fin (m - (fieldForm A).diag.rank) → K)
    where
  toLinearMap := (LinearMap.range A.mulVecLin).liftQ (quotientMatrix A).mulVecLin
    (quotientMatrix_ker A).ge
  invFun z := Submodule.Quotient.mk (liftQuotient A z)
  left_inv x := by
    refine Submodule.Quotient.induction_on _ x ?_
    intro b
    apply (Submodule.Quotient.eq _).mpr
    change liftQuotient A (quotientMatrix A *ᵥ b) - b ∈ LinearMap.range A.mulVecLin
    rw [← quotientMatrix_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      quotientMatrix_lift, sub_self]
  right_inv z := quotientMatrix_lift A z

/-- The induced isomorphism acts by the given matrix on every class. -/
theorem quotientEquiv_mk (b : Fin m → K) :
    quotientEquiv A (Submodule.Quotient.mk b) = quotientMatrix A *ᵥ b := rfl

end SHIGURE.Correction.Effective
