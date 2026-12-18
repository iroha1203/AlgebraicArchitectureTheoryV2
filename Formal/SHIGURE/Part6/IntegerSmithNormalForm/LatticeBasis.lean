import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Kernel and image bases after Lemma 21.24

## Implementation notes

The executable data are kernelMatrix and imageMatrix. The proof identifies
their columns with an actual mathlib basis of each submodule. In particular,
the noncomputable choice of inverse for a bijective linear map is only used
to package the basis, never in the computation of any vector or decision.
-/

namespace SHIGURE.Smith

open Matrix Module
universe u
variable {R : Type u} [CommRing R] {m n k : ℕ}

/-- Recognize an explicit generating matrix as the coordinate map of a basis. -/
theorem basis_of_columns (S : Submodule R (Fin m → R)) (B : Mat R m k)
    (hinj : Function.Injective (fun x => B *ᵥ x))
    (hmem : ∀ x, x ∈ S ↔ ∃ y, B *ᵥ y = x) :
    ∃ b : Basis (Fin k) R S, ∀ i j, (b j).val i = B i j := by
  let f : (Fin k → R) →ₗ[R] S :=
    B.mulVecLin.codRestrict S fun x => (hmem _).mpr ⟨x, rfl⟩
  have h : Function.Bijective f := by
    refine ⟨fun _ _ e => hinj (congrArg Subtype.val e), ?_⟩
    intro x
    obtain ⟨y, hy⟩ := (hmem x.val).mp x.property
    exact ⟨y, Subtype.ext hy⟩
  let e := LinearEquiv.ofBijective f h
  refine ⟨Basis.ofEquivFun e.symm, fun i j => ?_⟩
  rw [Basis.coe_ofEquivFun]
  change (B *ᵥ Pi.single j 1) i = B i j
  rw [Matrix.mulVec_single_one]
  rfl

namespace Form

variable [IsDomain R] {D : Arithmetic R} {A : Mat R m n} (f : Form D A)

/-- The last columns of V form a basis of the kernel, as in (19.6). -/
theorem kernel_basis :
    ∃ b : Basis (Fin (n - f.diag.rank)) R (LinearMap.ker A.mulVecLin),
      ∀ i j, (b j).val i = f.change.right.val i (trailing f.diag.cols j) := by
  obtain ⟨b, h⟩ := basis_of_columns (LinearMap.ker A.mulVecLin) f.kernelMatrix
    f.kernelMatrix_injective f.kernelMatrix_iff
  exact ⟨b, fun i j => (h i j).trans (f.kernelMatrix_apply i j)⟩

/-- The integer image basis retains every nonunit factor. -/
theorem image_basis :
    ∃ b : Basis (Fin f.diag.rank) R (LinearMap.range A.mulVecLin),
      ∀ i j, (b j).val i = f.imageMatrix i j :=
  basis_of_columns _ _ f.imageMatrix_injective f.imageMatrix_iff

end Form
end SHIGURE.Smith
