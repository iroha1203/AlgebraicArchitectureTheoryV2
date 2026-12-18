import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Shear

/-! # A nonunit factor, free columns and two kinds of obstruction

## Implementation notes

The original first row is (−4,2,0). An exchange followed by a column
addition gives (2,0,0). We record this particular reduction explicitly so
the two failure reasons can be read off its rows. The final checks use
the solver on the original matrix, without passing it that reduction.
-/

namespace SHIGURE.Smith.IntegerExamples

open Matrix

/-- A rank-one input with two free columns in Lemma 21.24. -/
def input : Mat ℤ 2 3 := Matrix.of fun i j =>
  if i = 0 then if j = 0 then -4 else if j = 1 then 2 else 0 else 0

/-- Two independent right-hand side coordinates. -/
def target (a b : ℤ) (i : Fin 2) := if i.val = 0 then a else b

/-- The matrix before the exchanges is not itself the required diagonal form. -/
theorem not_diagonal : IsEmpty (Diagonal integerStrategy.toArithmetic input) :=
  Diagonal.isEmpty_of_ne_zero _ (i := 0) (j := 1) (by decide) (by decide)

/-- Exchange the first two columns and add twice the new first to the new second. -/
def explicit : Form integerStrategy.toArithmetic input where
  mat := shearCols (swapCols input 0 1) 0 (Pi.single 1 2)
  change := (Transform.swapCols input 0 1).trans (Transform.shearCols _ 0 (Pi.single 1 2)
    (by simp))
  diag :=
    { rank := 1
      rows := by decide
      cols := by decide
      entries := fun _ => 2
      normal := fun _ => (integer_normal _).mpr (by decide)
      chain := fun _ _ _ => dvd_refl _
      apply := by decide }

/-- Only column operations were used in this particular reduction. -/
theorem left_one : explicit.change.left.val = 1 := by
  change (1 : Mat ℤ 2 2)ᵀ * (1 : Mat ℤ 2 2)ᵀ = 1
  simp

/-- In this example the two tests refer to different rows. -/
theorem tests (a b : ℤ) :
    explicit.Consistent (target a b) ↔ 2 ∣ a ∧ b = 0 := by
  rw [Form.consistent_iff, left_one, Matrix.one_mulVec]
  constructor
  · exact fun h => ⟨h.1 ⟨0, by decide⟩, h.2 1 (by decide)⟩
  · rintro ⟨ha, hb⟩
    constructor
    · intro i
      have e : i.val = 0 := by
        have h : i.val < 1 := i.isLt
        omega
      change (2 : ℤ) ∣ if i.val = 0 then a else b
      rwa [if_pos e]
    · intro i hi
      have h : 1 ≤ i.val := hi
      change (if i.val = 0 then a else b) = 0
      rwa [if_neg (by omega)]

/-- The first transformed coordinate is 4/2 and the other two vary independently. -/
theorem solutions (x : Fin 3 → ℤ) :
    input *ᵥ x = target 4 0 ↔ ∃ t : Fin 2 → ℤ,
      x = explicit.change.right.val *ᵥ assemble (show 1 ≤ 3 by decide) (fun _ => 2) t := by
  rw [explicit.solve_iff, and_iff_right ((tests _ _).mpr ⟨by decide, rfl⟩)]
  have h : explicit.fixed (target 4 0) = (fun _ => 2) := by
    funext i
    change integerStrategy.quot
      ((explicit.change.left.val *ᵥ target 4 0) (i.castLE explicit.diag.rows)) _ = 2
    rw [left_one, Matrix.one_mulVec, integer_quot]
    have e : i.val = 0 := by
      have k : i.val < 1 := i.isLt
      omega
    change (if i.val = 0 then (4 : ℤ) else 0) / 2 = 2
    rw [if_pos e]
    decide
  simp only [Form.solution_eq, h]
  rfl

/-- For 3 the zero-row constraint passes but the residue condition fails. -/
theorem residue : ¬ explicit.Consistent (target 3 0) :=
  fun h => (show ¬ (2 : ℤ) ∣ 3 by decide) ((tests _ _).mp h).1

/-- For (4,4) divisibility holds but the second row cannot produce 4. -/
theorem zero_row : ¬ explicit.Consistent (target 4 4) :=
  fun h => (show (4 : ℤ) ≠ 0 by decide) ((tests _ _).mp h).2

/-- The algorithm computed on the original matrix recognizes exactly these tests. -/
theorem solver_none_iff (a b : ℤ) :
    (integerForm input).solve (target a b) = none ↔ ¬ (2 ∣ a ∧ b = 0) := by
  rw [Form.solve_none_iff, explicit.exists_iff, tests]

/-- The solver finds an actual solution, and rejects each type of obstruction. -/
theorem solver_tests :
    (∃ x, (integerForm input).solve (target 4 0) = some x ∧ input *ᵥ x = target 4 0) ∧
    (integerForm input).solve (target 3 0) = none ∧
    (integerForm input).solve (target 4 4) = none := by
  refine ⟨?_, (solver_none_iff _ _).mpr (by decide), (solver_none_iff _ _).mpr (by decide)⟩
  cases h : (integerForm input).solve (target 4 0) with
  | none => exact ((solver_none_iff _ _).mp h ⟨by decide, rfl⟩).elim
  | some x => exact ⟨x, rfl, (integerForm input).solve_some _ h⟩

end SHIGURE.Smith.IntegerExamples
