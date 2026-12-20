import Formal.SHIGURE.Part6.LocalVisibilityGluing.AffineFactor
import Formal.SHIGURE.Part6.LocalVisibilityGluing.FieldElimination
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The matrix and row-space tests for local visibility

Theorem 20.19 and the local counterexample in Proposition 20.26.

## Implementation notes

The row space is the span of the actual rows. Over a field we extend
the image factor to a linear map and then take its matrix. The effective
test instead reduces the public matrix and scans its kernel columns,
so it uses no choice of an extension or a basis.
-/

namespace SHIGURE.LocalVisibility

open Matrix Smith

universe u m n p q
variable {R : Type u} [CommRing R]
variable {M : Type m} {N : Type n} {P : Type p} {Q : Type q}

section Matrix

variable [Fintype M] [Fintype N]

/-- Theorem 20.19 in the finite matrix coordinates (20.5). -/
theorem matrix_visible_iff (x₀ : M → R) (A : Matrix M N R)
    (B : Matrix P M R) (L : Matrix Q M R) (c : Q → R) :
    Visible (reading x₀ A.mulVecLin B.mulVecLin) (residual x₀ A.mulVecLin L.mulVecLin c) ↔
      LinearMap.ker (B * A).mulVecLin ≤ LinearMap.ker (L * A).mulVecLin := by
  rw [affine_visible_iff, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]

omit [Fintype M] in
/-- Kernel inclusion read in the coordinates used by the elimination procedure. -/
theorem matrix_ker_le_iff (B : Matrix M N R) (L : Matrix Q N R) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker L.mulVecLin ↔
      ∀ t, B *ᵥ t = 0 → L *ᵥ t = 0 :=
  ⟨fun h _ ht => h ht, fun h t ht => h t ht⟩

/-- Row inclusion always suffices, by applying a linear combination of
the public rows to the invisible direction. -/
theorem ker_le_of_row_le (B : Matrix M N R) (L : Matrix Q N R)
    (h : Submodule.span R (Set.range L.row) ≤ Submodule.span R (Set.range B.row)) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker L.mulVecLin := by
  rw [matrix_ker_le_iff]
  intro t ht
  funext i
  have hi := h (Submodule.subset_span (Set.mem_range_self (f := L.row) i))
  rw [← range_vecMulLinear] at hi
  obtain ⟨v, hv⟩ := hi
  change v ᵥ* B = L.row i at hv
  change L.row i ⬝ᵥ t = 0
  rw [← hv, ← Matrix.dotProduct_mulVec, ht, dotProduct_zero]

end Matrix

section Field

variable {K : Type u} [Field K] [Fintype M] [Fintype N]

/-- Over a field the linear factor on the actual image extends to an
ambient matrix, giving a row-by-row linear combination. -/
theorem exists_matrix_factor (B : Matrix M N K) (L : Matrix Q N K)
    (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker L.mulVecLin) :
    ∃ C : Matrix Q M K, L = C * B := by
  classical
  obtain ⟨f, hf⟩ := (linearFactor B.mulVecLin L.mulVecLin h).exists_extend
  refine ⟨LinearMap.toMatrix' f, Matrix.ext_iff_mulVec.mpr ?_⟩
  intro t
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exact ((LinearMap.congr_fun hf (B.mulVecLin.rangeRestrict t)).trans
    (linearFactor_apply B.mulVecLin L.mulVecLin h t)).symm

/-- Theorem 20.19. The kernel condition and row-space inclusion are
equivalent over every field, including matrices with no rows or columns. -/
theorem ker_le_iff_row_le (B : Matrix M N K) (L : Matrix Q N K) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker L.mulVecLin ↔
      Submodule.span K (Set.range L.row) ≤ Submodule.span K (Set.range B.row) := by
  refine ⟨?_, ker_le_of_row_le B L⟩
  intro h
  obtain ⟨C, rfl⟩ := exists_matrix_factor B L h
  rw [← range_vecMulLinear B]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨C.row i, rfl⟩

/-- Local visibility on an affine field family in row-space notation. -/
theorem visible_iff_row_le [Fintype P] (x₀ : M → K) (A : Matrix M N K)
    (B : Matrix P M K) (L : Matrix Q M K) (c : Q → K) :
    Visible (reading x₀ A.mulVecLin B.mulVecLin) (residual x₀ A.mulVecLin L.mulVecLin c) ↔
      Submodule.span K (Set.range (L * A).row) ≤ Submodule.span K (Set.range (B * A).row) := by
  rw [matrix_visible_iff, ker_le_iff_row_le]

end Field

section Elimination

variable {m n p q : ℕ} [IsDomain R] [DecidableEq R] (D : Strategy R)
variable (x₀ : Fin m → R) (A : Mat R m n) (B : Mat R p m) (L : Mat R q m) (c : Fin q → R)

/-- The elimination decision for (20.6), both over fields and on integer
lattices. The offset is irrelevant to the test. -/
theorem kernelViolation_none_iff_visible :
    kernelViolation D (B * A) (L * A) = none ↔
      Visible (reading x₀ A.mulVecLin B.mulVecLin) (residual x₀ A.mulVecLin L.mulVecLin c) := by
  rw [matrix_visible_iff, matrix_ker_le_iff, kernelViolation_none_iff]

/-- Proposition 20.26. A returned generator gives the two actual candidate
vectors, their equal readings, and different residuals. -/
theorem kernelViolation_pair {t : Fin n → R}
    (h : kernelViolation D (B * A) (L * A) = some t) :
    x₀ ∈ affine x₀ A.mulVecLin ∧ x₀ + A *ᵥ t ∈ affine x₀ A.mulVecLin ∧
      B *ᵥ x₀ = B *ᵥ (x₀ + A *ᵥ t) ∧ L *ᵥ x₀ - c ≠ L *ᵥ (x₀ + A *ᵥ t) - c := by
  obtain ⟨hr, he⟩ := kernelViolation_some D _ _ h
  refine ⟨⟨0, point_zero x₀ A.mulVecLin⟩, ⟨t, rfl⟩, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hr, add_zero]
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    intro eq
    have hz := sub_left_inj.mp eq
    exact he (add_left_cancel ((add_zero (L *ᵥ x₀)).trans hz)).symm

/-- Theorem 20.19. Finite Gaussian elimination tests row inclusion on the
computed matrices using only effective field operations and equality. -/
theorem gaussian_none_iff_row_le {K : Type u} [Field K] [DecidableEq K]
    (M : Mat K m n) (N : Mat K p n) :
    kernelViolation (fieldStrategy K) M N = none ↔
      Submodule.span K (Set.range N.row) ≤ Submodule.span K (Set.range M.row) := by
  rw [← ker_le_iff_row_le, matrix_ker_le_iff, kernelViolation_none_iff]

end Elimination
end SHIGURE.LocalVisibility
