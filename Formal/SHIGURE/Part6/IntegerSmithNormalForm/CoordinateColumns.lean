import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Coordinates

/-! # Coordinate columns of the two generating matrices

## Implementation notes

The first r and last n − r columns of V play different roles in Lemma 21.24.
We select them by right multiplication by rectangular matrices whose columns
are coordinate vectors. Multiplication by a selection matrix inserts zeros at
the complementary coordinates, including when either range is empty.
-/

namespace SHIGURE.Smith

open Matrix
universe u
variable {R : Type u} [CommRing R] {n r k : ℕ}

/-- The matrix having the indicated coordinate vectors as its columns. -/
def columns (R : Type u) [CommRing R] (e : Fin k → Fin n) : Mat R n k :=
  Matrix.of fun i j => if e j = i then 1 else 0

/-- On a selected row, applying the matrix reads the corresponding input. -/
theorem columns_apply {e : Fin k → Fin n} (he : Function.Injective e)
    (x : Fin k → R) (j : Fin k) : (columns R e *ᵥ x) (e j) = x j := by
  simp [columns, Matrix.mulVec, dotProduct, he.eq_iff]

/-- All other rows are zero. -/
theorem columns_other {e : Fin k → Fin n} (x : Fin k → R) (i : Fin n)
    (hi : ∀ j, e j ≠ i) : (columns R e *ᵥ x) i = 0 := by
  simp [columns, Matrix.mulVec, dotProduct, hi]

/-- Coordinate insertion is injective for every injective list of column indices. -/
theorem columns_injective {e : Fin k → Fin n} (he : Function.Injective e) :
    Function.Injective (fun x => columns R e *ᵥ x) := by
  intro x y h
  funext i
  exact (columns_apply he x i).symm.trans ((congrFun h _).trans (columns_apply he y i))

/-- Indexing the free columns preserves their identity. -/
theorem trailing_injective (h : r ≤ n) : Function.Injective (trailing h) := by
  intro i j e
  have k := congrArg Fin.val e
  simp only [trailing_val] at k
  exact Fin.ext (Nat.add_left_cancel k)

/-- A leading column index never selects a trailing coordinate. -/
theorem trailing_ne_head (h : r ≤ n) (i : Fin (n-r)) (j : Fin r) :
    trailing h i ≠ j.castLE h := by
  intro e
  have := congrArg Fin.val e
  simp only [trailing_val, Fin.val_castLE] at this
  omega

/-- Multiplication by the last n − r columns inserts zero in each pivot row. -/
theorem free_columns (h : r ≤ n) (x : Fin (n-r) → R) :
    columns R (trailing h) *ᵥ x = assemble h 0 x := by
  have e := eq_assemble h (0 : Fin r → R) (columns R (trailing h) *ᵥ x)
    (fun i => columns_other x _ (fun j => trailing_ne_head h j i))
  have hx : suffix h (columns R (trailing h) *ᵥ x) = x :=
    funext (columns_apply (trailing_injective h) x)
  rwa [hx] at e

/-- Multiplication by the first r columns inserts zero in each free row. -/
theorem leading_columns (h : r ≤ n) (x : Fin r → R) :
    columns R (Fin.castLE h) *ᵥ x = assemble h x 0 := by
  have e := eq_assemble h x (columns R (Fin.castLE h) *ᵥ x)
    (columns_apply (e := Fin.castLE h) (fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)) x)
  have hx : suffix h (columns R (Fin.castLE h) *ᵥ x) = 0 :=
    funext fun i => columns_other x _ (fun j => (trailing_ne_head h i j).symm)
  rwa [hx] at e

/-- The selected column is exactly the corresponding column of the original matrix. -/
theorem mul_columns {m : ℕ} (A : Mat R m n) (e : Fin k → Fin n) (i j) :
    (A * columns R e) i j = A i (e j) := by
  simp [columns, Matrix.mul_apply]

end SHIGURE.Smith
