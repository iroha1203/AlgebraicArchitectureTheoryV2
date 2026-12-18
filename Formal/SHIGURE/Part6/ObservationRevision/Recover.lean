import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve

/-! # Updating the entire solution fiber in Theorem 19.7

## Implementation notes

The form is an input to the update. Only the right-hand side is
transformed and tested. Success returns a function of all free
parameters, so infinite solution sets require no enumeration.
-/

namespace SHIGURE.Smith.Form
open Matrix
universe u
variable {R : Type u} [CommRing R] [DecidableEq R] {m n : ℕ}
  {D : Arithmetic R} {A : Mat R m n} (f : Form D A) (b : Fin m → R)

/-- Reuse (19.4) for a new right-hand side, returning the entire parametrization. -/
def recover : Option ((Fin (n - f.diag.rank) → R) → Fin n → R) :=
  letI := f.decideConsistent b
  if f.Consistent b then some (f.solution b) else none

/-- The function is returned exactly under (19.5). -/
theorem recover_some_iff (g) :
    f.recover b = some g ↔ f.Consistent b ∧ f.solution b = g := by
  simp [recover]

variable [IsDomain R]

/-- Failure rules out all solutions for this update. -/
theorem recover_none_iff : f.recover b = none ↔ ¬ ∃ x, A *ᵥ x = b := by
  rw [f.exists_iff]
  simp [recover]

/-- No solution is lost or repeated in the returned fiber. -/
theorem recover_spec {g} (h : f.recover b = some g) :
    Function.Injective g ∧ Set.range g = {x | A *ᵥ x = b} := by
  obtain ⟨hc, rfl⟩ := (f.recover_some_iff b _).mp h
  refine ⟨f.solution_injective b, Set.ext fun x => ?_⟩
  rw [Set.mem_setOf, f.solve_iff, and_iff_right hc]
  exact exists_congr fun _ => eq_comm

end SHIGURE.Smith.Form
