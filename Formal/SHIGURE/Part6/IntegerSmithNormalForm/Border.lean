import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform
import Mathlib.Algebra.BigOperators.Fin

/-! # Recursion on the remaining block in Lemmas 21.24 and 19.6

## Implementation notes

Once a pivot has been isolated, the two changes of basis on the remaining
block extend by the identity on the first coordinate. We use `Fin.cases`
to assemble the block diagonal matrix directly in the original bases.
`Matrix.fromBlocks` would require reindexing sum types at each recursive step.
Extraction uses `Matrix.submatrix` with the two successor maps. These formulas
also apply when the remaining block has no rows or no columns.
-/

namespace SHIGURE.Smith

universe u

variable {R : Type u} {m n k : ℕ}

/-- The remaining block for the induction in Lemmas 21.24 and 19.6. -/
def tail (A : Mat R (m + 1) (n + 1)) : Mat R m n :=
  A.submatrix Fin.succ Fin.succ

/-- Simplify an entry of `tail` to its original coordinates. -/
@[simp] theorem tail_apply (A : Mat R (m + 1) (n + 1)) (i : Fin m) (j : Fin n) :
    tail A i j = A i.succ j.succ := rfl

variable [CommRing R]

/-- Adjoin an isolated pivot to the remaining block in (21.16) and (19.4). -/
def border (a : R) (B : Mat R m n) : Mat R (m + 1) (n + 1) :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j)
    (fun i' => Fin.cases 0 (B i') j) i

/-- Simplify the leading entry of `border` to the pivot. -/
@[simp] theorem border_zero_zero (a : R) (B : Mat R m n) :
    border a B 0 0 = a := rfl

/-- Simplify entries of `border` to the right of the pivot to zero. -/
@[simp] theorem border_zero_succ (a : R) (B : Mat R m n) (j : Fin n) :
    border a B 0 j.succ = 0 := rfl

/-- Simplify entries of `border` below the pivot to zero. -/
@[simp] theorem border_succ_zero (a : R) (B : Mat R m n) (i : Fin m) :
    border a B i.succ 0 = 0 := rfl

/-- Simplify entries of `border` in the remaining block to entries of that block. -/
@[simp] theorem border_succ_succ (a : R) (B : Mat R m n) (i : Fin m) (j : Fin n) :
    border a B i.succ j.succ = B i j := rfl

/-- Reconstruct the matrix once the first column and row have been cleared
as in the pivot step of Lemmas 21.24 and 19.6. -/
theorem border_tail (A : Mat R (m + 1) (n + 1))
    (col : ∀ i : Fin m, A i.succ 0 = 0) (row : ∀ j : Fin n, A 0 j.succ = 0) :
    border (A 0 0) (tail A) = A := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [col, row]

/-- Products in (21.16) and (19.4) act separately on the two diagonal blocks. -/
theorem border_mul_border (a b : R) (A : Mat R m n) (B : Mat R n k) :
    border a A * border b B = border (a * b) (A * B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The identity extends to the identity, as required for the two inverse laws. -/
theorem border_one_one : border (1 : R) (1 : Mat R m m) = 1 := by
  ext i j
  have h (j : Fin m) : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply, h]

/-- Extend a basis change and its inverse by the identity on the pivot coordinate. -/
private def borderUnit (U : GL R m) : GL R (m + 1) where
  val := border 1 U.val
  inv := border 1 U.inv
  val_inv := by rw [border_mul_border, one_mul, U.val_inv, border_one_one]
  inv_val := by rw [border_mul_border, one_mul, U.inv_val, border_one_one]

/-- Lift the recursive reduction in Lemmas 21.24 and 19.6 while fixing the pivot. -/
def Transform.border {A B : Mat R m n} (f : Transform A B) (a : R) :
    Transform (SHIGURE.Smith.border a A) (SHIGURE.Smith.border a B) where
  left := borderUnit f.left
  right := borderUnit f.right
  equation := by
    dsimp only [borderUnit]
    rw [border_mul_border, border_mul_border, one_mul, mul_one, f.equation]

end SHIGURE.Smith
