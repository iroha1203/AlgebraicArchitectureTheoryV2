import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform

/-! # A sign change with a residue obstruction (Lemma 21.24)

A single negative pivot already distinguishes integer solvability from
solvability over a field. We use the two directions of the original matrix
equation, including the changed right-hand side.
-/

namespace SHIGURE.Smith.SignExample

open Matrix

/-- The one by one matrix with coefficient −2. -/
def input : Mat ℤ 1 1 := Matrix.of fun _ _ => -2

/-- Change the row sign to get the positive coefficient. -/
def changeSign : Transform input (-input) :=
  Transform.rows (-1) (by simp)

/-- The original right-hand side −2 gives the solution 1. -/
theorem soluble : input *ᵥ (fun _ => 1) = fun _ => -2 := by
  have h := (changeSign.solve_iff (fun _ => -2) (fun _ => 1)).mpr (by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    simp [changeSign, Transform.rows, input, Matrix.mulVec, dotProduct])
  simpa [changeSign, Transform.rows] using h

/-- An odd right-hand side fails the divisibility test after the sign change. -/
theorem insoluble : ¬ ∃ x, input *ᵥ x = fun _ => 1 := by
  rintro ⟨x, h⟩
  obtain ⟨y, hy, _⟩ := (changeSign.all_solutions _ x).mp h
  have e := congrFun hy 0
  simp [changeSign, Transform.rows, input, Matrix.mulVec, dotProduct] at e
  omega

end SHIGURE.Smith.SignExample
