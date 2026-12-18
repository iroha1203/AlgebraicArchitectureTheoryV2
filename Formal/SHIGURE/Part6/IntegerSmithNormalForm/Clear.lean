import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Pivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Border
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Shear

/-! # Isolating and testing a pivot in Lemmas 21.24 and 19.6

## Implementation notes

The row additions fix the first row, so both sets of exact quotients can
be computed from the input. The column additions then preserve the zeros
below the pivot. Using the two shears records both changes of basis, which
would be lost by simply replacing the divisible entries with zeros.
When the remaining block fails the divisibility test, adding one of its
rows keeps the pivot fixed and supplies the entry for the next reduction.
-/

namespace SHIGURE.Smith

universe u

variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Exact division in Lemmas 21.24 and 19.6 cancels a divisible entry on either axis. -/
private theorem Arithmetic.add_neg_quot_mul_eq_zero (D : Arithmetic R) {a b : R} (h : a ∣ b) :
    b + (-D.quot b a) * a = 0 := by
  rw [neg_mul, D.exact_mul a b h, add_neg_cancel]

/-- Isolate the pivot once both divisibility tests in Lemmas 21.24 and 19.6 succeed. -/
def Arithmetic.clear (D : Arithmetic R) (A : Mat R (m+1) (n+1))
    (hc : ∀ i, A 0 0 ∣ A i 0) (hr : ∀ j, A 0 0 ∣ A 0 j) :
    Result A (fun B => B = border (A 0 0) (tail B)) := by
  let c : Fin (m+1) → R := Fin.cases 0 fun i => -D.quot (A i.succ 0) (A 0 0)
  let r : Fin (n+1) → R := Fin.cases 0 fun j => -D.quot (A 0 j.succ) (A 0 0)
  let B := shearRows A 0 c
  let C := shearCols B 0 r
  refine ⟨C, (Transform.shearRows A 0 c rfl).trans (Transform.shearCols B 0 r rfl), ?_⟩
  have firstRow (j) : B 0 j = A 0 j := by
    simp only [B, shearRows_apply, show c 0 = 0 from rfl, zero_mul, add_zero]
  have firstCol (i) : C i 0 = B i 0 := by
    simp only [C, shearCols_apply, show r 0 = 0 from rfl, zero_mul, add_zero]
  have col (i : Fin m) : C i.succ 0 = 0 := by
    simp only [firstCol, B, shearRows_apply]
    exact D.add_neg_quot_mul_eq_zero (hc i.succ)
  have row (j : Fin n) : C 0 j.succ = 0 := by
    simp only [C, shearCols_apply, firstRow]
    exact D.add_neg_quot_mul_eq_zero (hr j.succ)
  simpa only [firstCol, firstRow] using (border_tail C col row).symm

/-- In Lemmas 21.24 and 19.6 a failed test in the remaining block gives a failed
first-row test by adding the offending row to the pivot row. -/
def expose (a : R) (B : Mat R m n) (i : Fin m) (j : Fin n) (h : ¬ a ∣ B i j) :
    Result (border a B) (fun C => C 0 0 = a ∧ ¬ a ∣ C 0 j.succ) := by
  refine ⟨_, Transform.shearRows (border a B) i.succ (Pi.single 0 1) (by simp), ?_⟩
  simpa [shearRows_apply] using h

end SHIGURE.Smith
