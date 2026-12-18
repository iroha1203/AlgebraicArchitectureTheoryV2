import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform

/-! # Leading and free coordinates of a finite column

## Implementation notes

The solution formula keeps the first r entries and lets the remaining
n − r entries vary independently. These operations use the actual index
order even when r is zero or when there are no free entries.
-/

namespace SHIGURE.Smith

universe u
variable {X : Type u} {r n : ℕ}

/-- Insert a free index after the first r indices. -/
def trailing (h : r ≤ n) (i : Fin (n-r)) : Fin n := ⟨r + i.val, by omega⟩

/-- The coordinate immediately after the last pivot has offset zero. -/
@[simp] theorem trailing_val (h : r ≤ n) (i : Fin (n-r)) :
    (trailing h i).val = r + i.val := rfl

/-- Restrict a vector to the trailing coordinates. -/
def suffix (h : r ≤ n) (x : Fin n → X) (i : Fin (n-r)) : X :=
  x (trailing h i)

/-- Build a vector from prescribed coordinates and a free vector. -/
def assemble (h : r ≤ n) (x : Fin r → X) (y : Fin (n-r) → X) (i : Fin n) : X :=
  if hi : i.val < r then x ⟨i.val, hi⟩ else y ⟨i.val-r, by omega⟩

/-- Access one of the leading entries. -/
@[simp] theorem assemble_head (h : r ≤ n) (x : Fin r → X) (y : Fin (n-r) → X) (i : Fin r) :
    assemble h x y (i.castLE h) = x i := by
  simp [assemble]

/-- Access any entry after the last pivot. -/
theorem assemble_free (h : r ≤ n) (x : Fin r → X) (y : Fin (n-r) → X)
    (i : Fin n) (hi : r ≤ i.val) : assemble h x y i = y ⟨i.val-r, by omega⟩ := by
  simp only [assemble, dif_neg (not_lt.mpr hi)]

/-- Recover any free coordinate in (21.16). -/
@[simp] theorem assemble_trailing (h : r ≤ n) (x : Fin r → X) (y : Fin (n-r) → X)
    (i : Fin (n-r)) : assemble h x y (trailing h i) = y i := by
  rw [assemble_free _ _ _ _ (by simp)]
  exact congrArg y (Fin.ext (by simp))

/-- The chosen trailing parameters can be recovered uniquely. -/
@[simp] theorem suffix_assemble (h : r ≤ n) (x : Fin r → X) (y : Fin (n-r) → X) :
    suffix h (assemble h x y) = y := funext (assemble_trailing h x y)

/-- Characterization independent of the representation of a free coordinate. -/
theorem eq_assemble (h : r ≤ n) (x : Fin r → X) (z : Fin n → X)
    (hz : ∀ i : Fin r, z (i.castLE h) = x i) :
    z = assemble h x (suffix h z) := by
  funext i
  by_cases hi : i.val < r
  · exact (hz ⟨i.val, hi⟩).trans (assemble_head h x (suffix h z) ⟨i.val, hi⟩).symm
  · rw [assemble_free _ _ _ _ (le_of_not_gt hi)]
    exact congrArg z (Fin.ext (by simp only [trailing_val]; omega))

end SHIGURE.Smith
