import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform

/-! # Pivot placement and normalization in Lemmas 21.24 and 19.6

## Implementation notes

Reindexing by `Equiv.swap` places a chosen entry at the pivot even when one
of its indices is already correct. A unit multiplier covers both the sign
change over the integers and pivot normalization over a field. Each entry
is computed directly, since evaluating a full matrix product would sum
over a whole axis. The corresponding `Transform` records the permutation
or diagonal matrix and its inverse for (21.16) and (19.4).
-/

namespace SHIGURE.Smith

open Matrix
universe u

variable {R : Type u} {m n : ℕ}

/-- Exchange two rows to place a pivot in the chosen row. -/
def swapRows (A : Mat R m n) (i j : Fin m) : Mat R m n :=
  A.submatrix (Equiv.swap i j) id

/-- Read any entry of `swapRows` by permuting its row index. -/
theorem swapRows_apply (A : Mat R m n) (i j k : Fin m) (l : Fin n) :
    swapRows A i j k l = A (Equiv.swap i j k) l := rfl

/-- Simplify a lookup at the target row of `swapRows` to the source entry. -/
@[simp] theorem swapRows_left (A : Mat R m n) (i j : Fin m) (k : Fin n) :
    swapRows A i j i k = A j k := by
  rw [swapRows_apply, Equiv.swap_apply_left]

/-- Exchange two columns to place a pivot in the chosen column. -/
def swapCols (A : Mat R m n) (i j : Fin n) : Mat R m n :=
  A.submatrix id (Equiv.swap i j)

/-- Read any entry of `swapCols` by permuting its column index. -/
theorem swapCols_apply (A : Mat R m n) (i j : Fin n) (k : Fin m) (l : Fin n) :
    swapCols A i j k l = A k (Equiv.swap i j l) := rfl

/-- Simplify a lookup at the target column of `swapCols` to the source entry. -/
@[simp] theorem swapCols_left (A : Mat R m n) (i j : Fin n) (k : Fin m) :
    swapCols A i j k i = A k j := by
  rw [swapCols_apply, Equiv.swap_apply_left]

variable [CommRing R]

/-- Scale a pivot row by a unit, in particular by `-1` in Lemma 21.24. -/
def scaleRow (A : Mat R m n) (i : Fin m) (u : Rˣ) : Mat R m n :=
  Matrix.of fun k l => if k = i then u.val * A k l else A k l

/-- Read `scaleRow` on the pivot row or any untouched row. -/
theorem scaleRow_apply (A : Mat R m n) (i : Fin m) (u : Rˣ) (k : Fin m) (l : Fin n) :
    scaleRow A i u k l = if k = i then u.val * A k l else A k l := rfl

/-- Simplify a lookup on the scaled row to a product in the coefficient ring. -/
@[simp] theorem scaleRow_self (A : Mat R m n) (i : Fin m) (u : Rˣ) (k : Fin n) :
    scaleRow A i u i k = u.val * A i k := by
  rw [scaleRow_apply, if_pos rfl]

/-- The permutation matrix for `swapRows` acts by left multiplication. -/
private theorem swapRows_one_mul (A : Mat R m n) (i j : Fin m) :
    swapRows (1 : Mat R m m) i j * A = swapRows A i j :=
  Matrix.one_submatrix_mul (Equiv.swap i j) (Equiv.refl _) A

/-- Swapping twice gives the inverse identity needed for the multiplier in (19.4). -/
private theorem swapRows_one_sq (i j : Fin m) :
    swapRows (1 : Mat R m m) i j * swapRows (1 : Mat R m m) i j = 1 := by
  rw [swapRows_one_mul]
  ext k l
  rw [swapRows_apply, swapRows_apply, Equiv.swap_apply_self]

/-- Record the row exchange and its inverse in the left multiplier of (21.16). -/
def Transform.swapRows (A : Mat R m n) (i j : Fin m) :
    Transform A (SHIGURE.Smith.swapRows A i j) :=
  Transform.rows ⟨_, _, swapRows_one_sq i j, swapRows_one_sq i j⟩ (swapRows_one_mul A i j)

/-- Transpose a row exchange to accumulate the column exchange on the right. -/
def Transform.swapCols (A : Mat R m n) (i j : Fin n) :
    Transform A (SHIGURE.Smith.swapCols A i j) :=
  (Transform.swapRows Aᵀ i j).transpose

/-- A diagonal change of basis for `scaleRow` has entrywise inverse units. -/
private def diagonalUnit (d : Fin m → Rˣ) : GL R m where
  val := diagonal fun k => (d k).val
  inv := diagonal fun k => (d k).inv
  val_inv := by simp only [diagonal_mul_diagonal, Units.val_inv, diagonal_one]
  inv_val := by simp only [diagonal_mul_diagonal, Units.inv_val, diagonal_one]

/-- Accumulate a pivot normalization on the left in (21.16) and (19.4). -/
def Transform.scaleRow (A : Mat R m n) (i : Fin m) (u : Rˣ) :
    Transform A (SHIGURE.Smith.scaleRow A i u) :=
  Transform.rows (diagonalUnit fun k => if k = i then u else 1) (by
    ext k l
    rw [diagonalUnit, diagonal_mul, scaleRow_apply]
    by_cases h : k = i <;> simp [h])

end SHIGURE.Smith
