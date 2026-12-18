import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm

/-! # Intermediate certificates need real progress

## Implementation notes

A one-by-one zero matrix cannot be changed into a unit or support a
normalized pivot. This tests the intermediate certificates separately.
There can be no such counterexample for the final Form of a strategy:
Strategy.reduce supplies it for every matrix, using rank zero here.
-/

namespace SHIGURE.Smith.ZeroObstructions

/-- Both multiplications preserve the zero input. -/
private theorem remains_zero {B : Mat ℤ 1 1} (f : Transform 0 B) : B = 0 := by
  rw [← f.equation, Matrix.mul_zero, Matrix.zero_mul]

/-- An invertible transformation cannot turn zero into one. -/
theorem no_unit : IsEmpty (Transform (0 : Mat ℤ 1 1) 1) :=
  ⟨fun f => one_ne_zero (remains_zero f)⟩

/-- Even a single normalized leading entry is impossible. -/
theorem no_progress :
    IsEmpty (Result (0 : Mat ℤ 1 1) (fun B => integerStrategy.normal (B 0 0))) := by
  constructor
  intro r
  have h := integerStrategy.nonzero _ r.spec
  rw [remains_zero r.change] at h
  exact h rfl

/-- A split must have a genuine first invariant factor. -/
theorem no_split : IsEmpty (Split integerStrategy (0 : Mat ℤ (0+1) (0+1))) := by
  constructor
  intro s
  apply integerStrategy.nonzero _ s.normal
  rw [← border_zero_zero s.pivot s.rest, remains_zero s.change]
  rfl

end SHIGURE.Smith.ZeroObstructions
