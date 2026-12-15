import Formal.SHIGURE.Part4.HomologicalFoundations.MinorIdeal
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Adjoining a generator and its defining relation (Appendix C.9, Lemma C.11)

Implementation notes. The block matrix of C.11 has one new row and column.
`Option` marks both by `none` and keeps the original indices under `some`.
Using `Matrix.fromBlocks` with a singleton block would require reindexing
the resulting sum types to these indices for the presentation comparison.
-/

noncomputable section
namespace SHIGURE.Fitting

open Matrix
universe u v w
variable {R : Type u} [CommRing R] {m : Type v} {n : Type w}

/-- The diagonal extension in C.11 after eliminating the old coordinates
from the relation defining the new generator. -/
def extend (D : Matrix m n R) : Matrix (Option m) (Option n) R :=
  Matrix.of fun i j => match i, j with
    | none, none => 1
    | some a, some b => D a b
    | _, _ => 0

/-- The coefficient of the new generator in its own relation in C.11. Simplify to one. -/
@[simp] theorem extend_none_none (D : Matrix m n R) : extend D none none = 1 := rfl

/-- The old relations of C.11 involve only old generators. Simplify to zero. -/
@[simp] theorem extend_none_some (D : Matrix m n R) (j : n) :
    extend D none (some j) = 0 := rfl

/-- The new relation of C.11 has zero old coordinates after elimination. Simplify to zero. -/
@[simp] theorem extend_some_none (D : Matrix m n R) (i : m) :
    extend D (some i) none = 0 := rfl

/-- The old presentation block of C.11 is unchanged. Simplify to an entry of D. -/
@[simp] theorem extend_some_some (D : Matrix m n R) (i : m) (j : n) :
    extend D (some i) (some j) = D i j := rfl

/-- A cofactor in C.11 using only old rows either has a zero column
or is a minor of the original matrix. -/
private theorem minor_extend_mem_of_old_rows (D : Matrix m n R) {k : ℕ}
    (r : Fin k → Option m) (c : Fin k → Option n) (hr : ∀ i, r i ≠ none) :
    ((extend D).submatrix r c).det ∈ minors D k := by
  obtain ⟨r', hr'⟩ := Classical.axiomOfChoice fun i => Option.ne_none_iff_exists'.mp (hr i)
  by_cases hc : ∃ j, c j = none
  · obtain ⟨j, hj⟩ := hc
    rw [det_eq_zero_of_column_eq_zero j]
    · exact (minors D k).zero_mem
    · intro i
      rw [submatrix_apply, hr' i, hj, extend_some_none]
  obtain ⟨c', hc'⟩ := Classical.axiomOfChoice fun j =>
    Option.ne_none_iff_exists'.mp (show c j ≠ none from fun h => hc ⟨j, h⟩)
  have h : (extend D).submatrix r c = D.submatrix r' c' := by
    ext i j
    rw [submatrix_apply, hr' i, hc' j, extend_some_some, submatrix_apply]
  rw [h]
  exact minor_mem D r' c'

/-- For the forward inclusion in C.11, expand along the new row when present.
Two copies of that row would force the determinant to vanish. -/
private theorem minor_extend_mem (D : Matrix m n R) {k : ℕ}
    (r : Fin (k + 1) → Option m) (c : Fin (k + 1) → Option n) :
    ((extend D).submatrix r c).det ∈ minors D k := by
  by_cases hz : ((extend D).submatrix r c).det = 0
  · rw [hz]
    exact (minors D k).zero_mem
  obtain ⟨i, hi⟩ : ∃ i : Fin (k + 1), ∀ a : Fin k, r (i.succAbove a) ≠ none := by
    by_cases hr : ∃ i, r i = none
    · obtain ⟨i, hi⟩ := hr
      refine ⟨i, fun a ha => hz (det_zero_of_row_eq (Fin.succAbove_ne i a) ?_)⟩
      funext j
      rw [submatrix_apply, submatrix_apply, ha, hi]
    · exact ⟨0, fun a ha => hr ⟨_, ha⟩⟩
  rw [det_succ_row _ i]
  refine Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
  rw [submatrix_submatrix]
  exact minor_extend_mem_of_old_rows D _ _ hi

/-- The reverse inclusion in C.11 uses minors beginning with the unit block. -/
private theorem minor_mem_extend (D : Matrix m n R) {k : ℕ}
    (r : Fin k → m) (c : Fin k → n) :
    (D.submatrix r c).det ∈ minors (extend D) (k + 1) := by
  let r' : Fin (k + 1) → Option m := Fin.cons none (some ∘ r)
  let c' : Fin (k + 1) → Option n := Fin.cons none (some ∘ c)
  have h : ((extend D).submatrix r' c').det = (D.submatrix r c).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    have hsub : ((extend D).submatrix r' c').submatrix Fin.succ
        (0 : Fin (k + 1)).succAbove = D.submatrix r c := by
      ext i j
      simp [r', c']
    rw [hsub]
    simp [r', c']
  rw [← h]
  exact minor_mem (extend D) r' c'

/-- Lemma C.11, stabilization step. Adjoining a generator with its defining
relation increases the minor order by one and preserves the generated ideal. -/
theorem minors_extend (D : Matrix m n R) (k : ℕ) :
    minors (extend D) (k + 1) = minors D k :=
  le_antisymm (minors_le (minor_extend_mem D)) (minors_le (minor_mem_extend D))

end SHIGURE.Fitting
