import Formal.SHIGURE.Part4.HomologicalFoundations.MinorIdeal

/-!
# Minors of a product (Appendix C.9, Lemma C.11)

Implementation notes. Expanding the determinant in the rows gives a sum over
all choices of intermediate indices. Each choice already indexes a generator
of `minors`, so we can keep repeated indices and avoid sorting the choices.
Transposition gives the corresponding statement for column operations.
-/

noncomputable section
namespace SHIGURE.Fitting

open Matrix
universe u v w z
variable {R : Type u} [CommRing R] {m : Type v} {n : Type w} {p : Type z}

/-- Swapping the two index lists exchanges row and column operations in C.11. -/
theorem minors_transpose (D : Matrix m n R) (k : ℕ) : minors Dᵀ k = minors D k := by
  apply le_antisymm
  · apply minors_le
    intro r c
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact minor_mem D c r
  · apply minors_le
    intro r c
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
    exact minor_mem Dᵀ c r

/-- C.11, row operations. Each new row is a finite linear combination of rows of `D`. -/
theorem minors_mul_le_right [Fintype n] (A : Matrix m n R) (D : Matrix n p R) (k : ℕ) :
    minors (A * D) k ≤ minors D k := by
  apply minors_le
  intro r c
  let g : Fin k → n → Fin k → R := fun i t j => A (r i) t * D t (c j)
  have rows : (A * D).submatrix r c = Matrix.of (fun i => ∑ t, g i t) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, g]
  let F := (Matrix.detRowAlternating (n := Fin k) (R := R)).toMultilinearMap
  rw [rows]
  change F (fun i => ∑ t, g i t) ∈ minors D k
  rw [F.map_sum (α := fun _ => n) g]
  apply Submodule.sum_mem
  intro s _
  let v : Fin k → R := fun i => A (r i) (s i)
  change (Matrix.of (fun i j => v i * D.submatrix s c i j)).det ∈ minors D k
  rw [Matrix.det_mul_column v (D.submatrix s c)]
  exact Ideal.mul_mem_left _ _ (minor_mem D s c)

/-- C.11, column operations. A finite linear recombination of the relations in
`A` preserves membership of each minor in the original ideal. -/
theorem minors_mul_le_left [Fintype n] (A : Matrix m n R) (D : Matrix n p R) (k : ℕ) :
    minors (A * D) k ≤ minors A k := by
  rw [← minors_transpose (A * D), Matrix.transpose_mul, ← minors_transpose A]
  exact minors_mul_le_right Dᵀ Aᵀ k

end SHIGURE.Fitting
