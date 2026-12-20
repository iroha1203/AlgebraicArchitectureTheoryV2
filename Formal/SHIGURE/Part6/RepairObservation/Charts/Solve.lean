import Formal.SHIGURE.Part6.RepairObservation.Charts.Schur
import Formal.SHIGURE.Part6.RepairObservation.Charts.Matrices

/-! # Regular particular solutions on the chosen chart

## Implementation notes

In the original coordinates the solution is obtained by inserting the
pivot solution into the selected columns. Thus the unselected entries are
zero without a global reordering. The image test is equality with the
reconstructed right hand side. Vanishing of the augmented higher minors
also implies this test, by applying the reconstruction formula at the last
column of the augmented matrix.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Pivot

open Matrix

variable {R : Type*} [CommRing R] {I : Type*} {N : Type*} {r : ℕ}
  (p : Pivot I N r) (A : Matrix I N R) [DecidableEq N]

/-- Insert the selected coordinates into the original column space. -/
def insertCols (p : Pivot I N r) (R : Type*) [CommRing R] : Matrix N (Fin r) R :=
  (1 : Matrix N N R).submatrix id p.col

/-- Insertion vanishes outside the list of selected columns. -/
theorem insertCols_free (v : Fin r → R) (j : N) (hj : ∀ a, j ≠ p.col a) :
    (p.insertCols R *ᵥ v) j = 0 := by
  simp [insertCols, mulVec, dotProduct, hj]

/-- With distinct columns, reading a selected entry recovers its value. -/
theorem insertCols_pivot (hi : Function.Injective p.col) (v : Fin r → R) (a : Fin r) :
    (p.insertCols R *ᵥ v) (p.col a) = v a := by
  simp [insertCols, mulVec, dotProduct, one_apply, hi.eq_iff]

/-- The regular formula of Proposition 21.13 with all free variables zero. -/
def solve (b : I → R) : N → R :=
  p.insertCols R *ᵥ ((p.block A)⁻¹ *ᵥ (b ∘ p.row))

/-- A coordinate outside the selected columns is set to zero. -/
theorem solve_free (b : I → R) (j : N) (hj : ∀ a, j ≠ p.col a) :
    p.solve A b j = 0 := by
  exact p.insertCols_free _ j hj

/-- No inverse other than the pivot determinant enters the solution. -/
theorem solve_formula (h : p.Valid A) (b : I → R) :
    p.solve A b = p.insertCols R *ᵥ
      (((↑h.unit.unit⁻¹ : R) • (p.block A).adjugate) *ᵥ (b ∘ p.row)) := by
  rw [solve, inverse_formula _ h.unit]

/-- Regularity in the coefficients and right hand side, on all points
of the pivot chart. -/
theorem map_solve (h : p.Valid A) (b : I → R) {S : Type*} [CommRing S] (φ : R →+* S) :
    φ ∘ p.solve A b = p.solve (A.map φ) (φ ∘ b) := by
  have hin : (p.insertCols R).map φ = p.insertCols S := by
    ext i j
    simp [insertCols, one_apply]
  have hm (v : Fin r → R) : φ ∘ (p.insertCols R *ᵥ v) = (p.insertCols R).map φ *ᵥ (φ ∘ v) :=
    funext (φ.map_mulVec (p.insertCols R) v)
  have hn (v : Fin r → R) : φ ∘ ((p.block A)⁻¹ *ᵥ v) = ((p.block A)⁻¹).map φ *ᵥ (φ ∘ v) :=
    funext (φ.map_mulVec (p.block A)⁻¹ v)
  rw [solve, hm, hin, hn, map_inverse _ h.unit]
  rfl

/-- At rank zero there are no pivot coordinates. The formula returns
the zero vector, including when there are no unknowns. -/
theorem solve_zero (p : Pivot I N 0) (b : I → R) : p.solve A b = 0 := by
  funext j
  exact p.solve_free A b j (fun a => Fin.elim0 a)

variable [Fintype N]

/-- The column insertion selects exactly the corresponding columns of A. -/
theorem mul_insertCols : A * p.insertCols R = A.submatrix id p.col :=
  mul_submatrix_one (Equiv.refl _) p.col A

/-- Applying the matrix to the formula reconstructs the right hand side
from the pivot rows. -/
theorem mul_solve (b : I → R) :
    A *ᵥ p.solve A b = (A.submatrix id p.col * (p.block A)⁻¹) *ᵥ (b ∘ p.row) := by
  rw [solve, mulVec_mulVec, mul_insertCols, mulVec_mulVec]

/-- The formula restricts to a section of the given matrix on its image. -/
theorem solve_image (h : p.Valid A) (v : N → R) :
    A *ᵥ p.solve A (A *ᵥ v) = A *ᵥ v := by
  rw [mul_solve]
  change _ *ᵥ (A.submatrix p.row id *ᵥ v) = _
  rw [mulVec_mulVec, ← h.expand]

/-- The equality test defining the consistency locus is necessary and
sufficient over the entire chart ring. -/
theorem solve_iff (h : p.Valid A) (b : I → R) :
    A *ᵥ p.solve A b = b ↔ ∃ v, A *ᵥ v = b := by
  constructor
  · exact fun e => ⟨p.solve A b, e⟩
  · rintro ⟨v, rfl⟩
    exact p.solve_image A h v

/-- The same ordered rows and original columns inside the augmented matrix. -/
def augmented (p : Pivot I N r) : Pivot I (N ⊕ Unit) r := ⟨p.row, Sum.inl ∘ p.col⟩

/-- Proposition 21.13, a particular solution from the specified invertible
minor and the higher equations of the augmented matrix. -/
theorem solve_augmented (b : I → R) (hp : IsUnit (p.block A).det)
    (hv : Vanishes (augment A b) (r + 1)) : A *ᵥ p.solve A b = b := by
  have h : p.augmented.Valid (augment A b) := ⟨hp, hv⟩
  rw [mul_solve]
  funext i
  exact congrArg (fun M => M i (Sum.inr ())) h.expand.symm

end SHIGURE.RepairCharts.Pivot
