import Formal.SHIGURE.Part6.RepairObservation.Charts.Inverse
import Formal.SHIGURE.Part6.RepairObservation.Charts.Minors
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The vanishing Schur complement on a determinantal chart

## Implementation notes

Border a chosen pivot by one arbitrary row and column. Using arbitrary
indices also handles rows and columns already in the pivot. The determinant
identity then proves the reconstruction formula for the full matrix without
choosing orders on the complementary rows and columns. For an explicitly
ordered block decomposition we obtain (21.12) with its lower block zero.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix

variable {R : Type*} [CommRing R] {I : Type*} {N : Type*} {r : ℕ}

namespace Pivot

variable (p : Pivot I N r) (A : Matrix I N R)

/-- The pivot with the row i and column j appended, ordered with the
new indices last. -/
def border (i : I) (j : N) : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) R :=
  fromBlocks (p.block A)
    (A.submatrix p.row (fun _ => j)) (A.submatrix (fun _ => i) p.col)
    (A.submatrix (fun _ => i) (fun _ => j))

/-- Each bordered determinant is a higher minor of the original matrix. -/
theorem border_zero (h : Vanishes A (r + 1)) (i : I) (j : N) :
    (p.border A i j).det = 0 := by
  let a := Sum.elim p.row (fun _ : Fin 1 => i)
  let b := Sum.elim p.col (fun _ : Fin 1 => j)
  have e : p.border A i j = A.submatrix a b := by
    ext (x | x) (y | y) <;> rfl
  rw [e, ← det_submatrix_equiv_self (finSumFinEquiv (m := r) (n := 1)).symm]
  exact h (a ∘ finSumFinEquiv.symm) (b ∘ finSumFinEquiv.symm)

/-- The determinant times the entry of the Schur complement is exactly
the corresponding higher minor in Proposition 21.13. -/
theorem border_formula (h : IsUnit (p.block A).det) (i : I) (j : N) :
    (p.border A i j).det = (p.block A).det *
      (A i j - (A.submatrix id p.col * (p.block A)⁻¹ * A.submatrix p.row id) i j) := by
  letI := (p.block A).invertibleOfIsUnitDet h
  rw [border, det_fromBlocks₁₁, det_fin_one, invOf_eq_nonsing_inv]
  rfl

/-- With the higher equations imposed, every entry agrees with its
reconstruction from the selected columns, inverse pivot and selected rows. -/
theorem Valid.expand {p : Pivot I N r} {A : Matrix I N R} (h : p.Valid A) :
    A = A.submatrix id p.col * (p.block A)⁻¹ * A.submatrix p.row id := by
  ext i j
  have e := p.border_zero A h.higher i j
  rw [p.border_formula A h.unit] at e
  exact sub_eq_zero.mp (h.unit.mul_right_eq_zero.mp e)

end Pivot

variable (P : Matrix (Fin r) (Fin r) R) (Q : Matrix (Fin r) N R)
  (B : Matrix I (Fin r) R) (S : Matrix I N R)

/-- Equation (21.12), the lower right block vanishes in the chart ring. -/
theorem schur_zero (hp : IsUnit P.det) (hv : Vanishes (fromBlocks P Q B S) (r + 1)) :
    S - B * P⁻¹ * Q = 0 := by
  let p : Pivot (Fin r ⊕ I) (Fin r ⊕ N) r := ⟨Sum.inl, Sum.inl⟩
  have h : p.Valid (fromBlocks P Q B S) := ⟨hp, hv⟩
  apply sub_eq_zero.mpr
  ext i j
  exact congrArg (fun A => A (Sum.inr i) (Sum.inr j)) h.expand

/-- The regular operations of (21.12) reduce a chart matrix to the
identity on the pivot coordinates and zero on all remaining coordinates. -/
theorem reduce_chart [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
    (hp : IsUnit P.det) (hv : Vanishes (fromBlocks P Q B S) (r + 1)) :
    rowOp P B * fromBlocks P Q B S * colOp P Q = fromBlocks 1 0 0 0 := by
  rw [reduce_blocks P Q B S hp, schur_zero P Q B S hp hv]

end SHIGURE.RepairCharts
