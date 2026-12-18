import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.SmithNormalForm

/-! # Computing (21.16) from an integer matrix

The two units, the rank and the diagonal entries below are projections of
a computation on the original input, with no supplied decomposition.
-/

namespace SHIGURE.Smith

variable {m n : ℕ}

/-- Lemma 21.24, the integer algorithm with positive pivots ordered by divisibility. -/
def integerForm (A : Mat ℤ m n) : Form integerStrategy.toArithmetic A :=
  integerStrategy.reduce A

/-- All the computed invariant factors are positive. -/
theorem integer_positive (A : Mat ℤ m n) (i) : 0 < (integerForm A).diag.entries i :=
  (integer_normal _).mp ((integerForm A).diag.normal i)

/-- Equation (21.16), including all rank and shape constraints. -/
theorem integer_smith_normal_form (A : Mat ℤ m n) :
    ∃ (U : GL ℤ m) (V : GL ℤ n) (r : ℕ) (d : Fin r → ℤ),
      r ≤ m ∧ r ≤ n ∧ (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      ∀ i j, (U.val * A * V.val) i j = if i.val = j.val then
        (if h : i.val < r then d ⟨i.val, h⟩ else 0) else 0 :=
  let f := integerForm A
  ⟨f.change.left, f.change.right, f.diag.rank, f.diag.entries, f.diag.rows,
    f.diag.cols, integer_positive A, f.diag.chain, f.equation⟩

end SHIGURE.Smith
