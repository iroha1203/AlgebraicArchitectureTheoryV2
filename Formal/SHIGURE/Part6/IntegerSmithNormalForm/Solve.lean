import Formal.SHIGURE.Part6.IntegerSmithNormalForm.SmithNormalForm
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Coordinates
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.DiagonalEquations

/-! # Solvability and the full solution fiber (Lemmas 19.6 and 21.24)

## Implementation notes

The independent equations use the first r entries of the transformed
right-hand side. No division at a zero pivot is required. The free parameters
are ordinary coordinates of length n − r. The formula still works in
dimension zero, with either no constraints or no unknowns.
-/

namespace SHIGURE.Smith.Form

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ} {D : Arithmetic R} {A : Mat R m n}
  (f : Form D A) (b : Fin m → R)

/-- The right-hand side after the computed row operations. -/
def rhs : Fin m → R := f.change.left.val *ᵥ b

/-- Equations (19.5) and (21.16), with the zero rows tested separately. -/
def Consistent : Prop :=
  (∀ i : Fin f.diag.rank, f.diag.entries i ∣ f.rhs b (i.castLE f.diag.rows)) ∧
  ∀ i : Fin m, f.diag.rank ≤ i.val → f.rhs b i = 0

/-- Access the divisibility and trailing-row tests on the original right-hand side. -/
theorem consistent_iff :
    f.Consistent b ↔
      (∀ i : Fin f.diag.rank, f.diag.entries i ∣ (f.change.left.val *ᵥ b) (i.castLE f.diag.rows)) ∧
      ∀ i : Fin m, f.diag.rank ≤ i.val → (f.change.left.val *ᵥ b) i = 0 := Iff.rfl

/-- Both tests are finite and use only the specified arithmetic. -/
def decideConsistent [DecidableEq R] : Decidable (f.Consistent b) :=
  letI : DecidableRel (fun x y : R => x ∣ y) := D.divides
  decidable_of_iff _ (f.consistent_iff b).symm

/-- Prescribed leading coordinates of y in Lemma 21.24. -/
def fixed (i : Fin f.diag.rank) : R :=
  D.quot (f.rhs b (i.castLE f.diag.rows)) (f.diag.entries i)

/-- Insert the free parameters and return to the given basis using V. -/
def solution (t : Fin (n - f.diag.rank) → R) : Fin n → R :=
  f.change.right.val *ᵥ assemble f.diag.cols (f.fixed b) t

/-- The change of basis and free coordinates in the solution formula. -/
theorem solution_eq (t : Fin (n - f.diag.rank) → R) :
    f.solution b t = f.change.right.val *ᵥ assemble f.diag.cols (f.fixed b) t := rfl

/-- Different choices of free coordinates always give different solutions. -/
theorem solution_injective : Function.Injective (f.solution b) := by
  intro t u h
  rw [solution_eq, solution_eq] at h
  have e := Transform.mulVec_injective f.change.right h
  simpa only [suffix_assemble] using congrArg (suffix f.diag.cols) e

variable [IsDomain R]

/-- The original equation in terms of the divisibility test and the free coordinates. -/
theorem solve_iff (x : Fin n → R) :
    A *ᵥ x = b ↔ f.Consistent b ∧ ∃ t, x = f.solution b t := by
  rw [f.change.all_solutions b x]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨hc, he⟩ := (f.diag.solution_iff y _).mp hy
    exact ⟨hc, suffix f.diag.cols y,
      hx.trans (congrArg (fun z => f.change.right.val *ᵥ z)
        (eq_assemble f.diag.cols (f.fixed b) y he))⟩
  · rintro ⟨hc, t, rfl⟩
    exact ⟨assemble f.diag.cols (f.fixed b) t,
      (f.diag.solution_iff _ _).mpr ⟨hc, assemble_head _ _ _⟩, rfl⟩

/-- Existence requires both types of tests, and when they pass zero parameters suffice. -/
theorem exists_iff : (∃ x, A *ᵥ x = b) ↔ f.Consistent b :=
  ⟨fun ⟨x, hx⟩ => ((f.solve_iff b x).mp hx).1,
   fun hc => ⟨_, (f.solve_iff b _).mpr ⟨hc, 0, rfl⟩⟩⟩

/-- For a consistent right-hand side all choices of the free vector are solutions. -/
theorem solution_spec (h : f.Consistent b) (t) : A *ᵥ f.solution b t = b :=
  (f.solve_iff b _).mpr ⟨h, t, rfl⟩

/-- An executable decision of image membership from (19.5). -/
def decideImage [DecidableEq R] : Decidable (∃ x, A *ᵥ x = b) :=
  letI := f.decideConsistent b
  decidable_of_iff _ (f.exists_iff b).symm

/-- Return a particular solution if possible, as needed by Chapter 18. -/
def solve [DecidableEq R] : Option (Fin n → R) :=
  letI := f.decideConsistent b
  if f.Consistent b then some (f.solution b 0) else none

/-- Failure of the solver excludes every integral solution in the integer instance. -/
theorem solve_none_iff [DecidableEq R] :
    f.solve b = none ↔ ¬ ∃ x, A *ᵥ x = b := by
  rw [f.exists_iff b]
  simp only [solve, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- The vector the solver returns solves the original system. -/
theorem solve_some [DecidableEq R] {x} (h : f.solve b = some x) : A *ᵥ x = b := by
  unfold solve at h
  split at h
  · cases h
    exact f.solution_spec b (by assumption) _
  · contradiction

end SHIGURE.Smith.Form
