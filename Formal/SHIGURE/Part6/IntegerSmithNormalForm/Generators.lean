import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.CoordinateColumns

/-! # Computing kernel and image generators from the same reduction

## Implementation notes

The trailing columns of V span the kernel. The images of the leading
columns span the image. Applying U to these image generators gives the
diagonal factors times their coordinate vectors. In particular these are
bases over a domain without dividing by any nonunit in the original ring.
-/

namespace SHIGURE.Smith.Form

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ} {D : Arithmetic R} {A : Mat R m n}
  (f : Form D A)

/-- The matrix of the kernel basis in (19.6) and after Lemma 21.24. -/
def kernelMatrix : Mat R n (n - f.diag.rank) :=
  f.change.right.val * columns R (trailing f.diag.cols)

/-- The image basis is computed on the original matrix, retaining integral factors. -/
def imageMatrix : Mat R m f.diag.rank :=
  A * (f.change.right.val * columns R (Fin.castLE f.diag.cols))

/-- Every kernel basis vector is a free column of V. -/
theorem kernelMatrix_apply (i j) :
    f.kernelMatrix i j = f.change.right.val i (trailing f.diag.cols j) :=
  mul_columns _ _ _ _

/-- The column description is compatible with arbitrary free parameters. -/
theorem kernelMatrix_mulVec (t) :
    f.kernelMatrix *ᵥ t = f.change.right.val *ᵥ assemble f.diag.cols 0 t := by
  rw [kernelMatrix, ← Matrix.mulVec_mulVec, free_columns]

/-- The images are exactly the columns of the diagonal transported back by U inverse. -/
theorem imageMatrix_eq :
    f.imageMatrix = f.change.left.inv * f.mat * columns R (Fin.castLE f.diag.cols) := by
  simp only [imageMatrix, ← f.change.equation, ← Matrix.mul_assoc,
    f.change.left.inv_val, Matrix.one_mul]

/-- The coordinate map with matrix U sends image generators to diagonal columns. -/
theorem imageMatrix_apply (i j) :
    (f.change.left.val * f.imageMatrix) i j = f.mat i (j.castLE f.diag.cols) := by
  rw [imageMatrix_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, f.change.left.val_inv,
    Matrix.one_mul, mul_columns]

/-- Apply the computed image basis to a vector of coefficients. -/
theorem imageMatrix_mulVec (x) :
    f.imageMatrix *ᵥ x = A *ᵥ (f.change.right.val *ᵥ assemble f.diag.cols x 0) := by
  rw [imageMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, leading_columns]

/-- Injectivity of the free-coordinate parametrization. -/
theorem kernelMatrix_injective : Function.Injective (fun x => f.kernelMatrix *ᵥ x) := by
  intro x y e
  simp only [kernelMatrix_mulVec] at e
  have h := Transform.mulVec_injective f.change.right e
  simpa only [suffix_assemble] using congrArg (suffix f.diag.cols) h

variable [IsDomain R]

/-- A vector lies in the kernel exactly when it is a combination of the computed columns. -/
theorem kernelMatrix_iff (x : Fin n → R) :
    A *ᵥ x = 0 ↔ ∃ t, f.kernelMatrix *ᵥ t = x := by
  rw [f.change.all_solutions, Matrix.mulVec_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e := eq_assemble f.diag.cols (0 : Fin f.diag.rank → R) y
      ((f.diag.kernel_iff y).mp hy)
    refine ⟨suffix f.diag.cols y, ?_⟩
    rw [kernelMatrix_mulVec, ← e]
  · rintro ⟨t, rfl⟩
    rw [kernelMatrix_mulVec]
    exact ⟨_, (f.diag.kernel_iff _).mpr (assemble_head _ _ _), rfl⟩

/-- No nonzero linear combination of the image generators vanishes. -/
theorem imageMatrix_injective : Function.Injective (fun x => f.imageMatrix *ᵥ x) := by
  intro x y e
  simp only [imageMatrix_mulVec] at e
  have h := congrArg (fun z => f.change.left.val *ᵥ z) e
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, f.change.equation] at h
  funext i
  have he := congrFun h (i.castLE f.diag.rows)
  rw [f.diag.mulVec_head, f.diag.mulVec_head, assemble_head, assemble_head] at he
  exact mul_left_cancel₀ (f.diag.entry_ne_zero i) he

/-- The image of the original matrix is exactly the span of the computed columns. -/
theorem imageMatrix_iff (b : Fin m → R) :
    (∃ x, A *ᵥ x = b) ↔ ∃ t, f.imageMatrix *ᵥ t = b := by
  constructor
  · intro h
    refine ⟨f.fixed b, ?_⟩
    rw [imageMatrix_mulVec]
    exact f.solution_spec b ((f.exists_iff b).mp h) 0
  · rintro ⟨t, rfl⟩
    exact ⟨_, (f.imageMatrix_mulVec t).symm⟩

/-- The affine solution formula used for normalization in Chapter 18. -/
theorem affine_iff (b : Fin m → R) {x₀ : Fin n → R} (h : A *ᵥ x₀ = b) (x : Fin n → R) :
    A *ᵥ x = b ↔ ∃ t, x = x₀ + f.kernelMatrix *ᵥ t := by
  rw [← h, ← sub_eq_zero, ← Matrix.mulVec_sub, f.kernelMatrix_iff]
  exact exists_congr fun t => by rw [eq_sub_iff_add_eq, add_comm, eq_comm]

end SHIGURE.Smith.Form
