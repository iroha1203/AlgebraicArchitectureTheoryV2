import Formal.SHIGURE.Part6.ObservationRevision.Recover
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.BezoutPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm

/-! # Arithmetic instances of the update in Theorem 19.7

## Implementation notes

For an arbitrary PID we choose (19.4) once, outside the quantifier
over b. When effective data are available use Form.recover on pidForm,
integerForm or fieldForm. The field case has no nonunit pivots.
-/

namespace SHIGURE.Smith
open Matrix
universe u
variable {m n : ℕ}

/-- One form suffices for every right-hand side over an arbitrary PID. -/
theorem pid_fibers {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : Mat R m n) :
    ∃ f : Form (classicalPidStrategy R).toArithmetic A,
      ∀ b x, A *ᵥ x = b ↔ f.Consistent b ∧ ∃ t, x = f.solution b t :=
  ⟨classicalPidForm A, fun b x => (classicalPidForm A).solve_iff b x⟩

/-- Reusing the integral form tests both nonunit factors and zero rows. -/
theorem integer_recover (A : Mat ℤ m n) (b : Fin m → ℤ) :
    let f := integerForm A
    f.recover b = some (f.solution b) ↔
      (∀ i : Fin f.diag.rank, f.diag.entries i ∣ (f.change.left.val *ᵥ b) (i.castLE f.diag.rows)) ∧
      ∀ i : Fin m, f.diag.rank ≤ i.val → (f.change.left.val *ᵥ b) i = 0 := by
  dsimp only
  rw [Form.recover_some_iff, and_iff_left rfl, Form.consistent_iff]

/-- Over a field Gaussian elimination leaves only the zero-row test. -/
theorem field_recover {K : Type u} [Field K] [DecidableEq K] (A : Mat K m n) (b : Fin m → K) :
    let f := fieldForm A
    f.recover b = some (f.solution b) ↔
      ∀ i : Fin m, f.diag.rank ≤ i.val → (f.change.left.val *ᵥ b) i = 0 := by
  dsimp only
  rw [Form.recover_some_iff, and_iff_left rfl, Form.consistent_iff]
  exact and_iff_right fun i => (field_entry A i).symm ▸ one_dvd _

end SHIGURE.Smith
