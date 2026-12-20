import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Minimum
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Field

/-! # Public completion on integer lattices and over effective fields

Proposition 20.26 with the two concrete arithmetic procedures.

## Implementation notes

The final interface reports results directly at the matrix coordinates
of the original input. Its negative result uses the matrices of the full
selection. The integer case takes no arithmetic parameter. The field
case requires only field operations and a scalar zero test.
-/

namespace SHIGURE.LocalVisibility.Affine.Menu

open scoped NNRat
universe r i d j
variable {I : Type i} [Fintype I] [LinearOrder I] {E : Type d} [Fintype E] [LinearOrder E]
variable {J : Type j} [Fintype J] [LinearOrder J]

section Matrices

variable {R : Type r} [CommRing R] {D : Data R I E} (M : Menu D J)

/-- Both verified completions or an explicit failure even after all additions. -/
abbrev Output (c : J → ℚ≥0) :=
  Supplement.Completions M.Good c ⊕ D.Failure (M.localMatrix Finset.univ)
    (M.sharedMatrix Finset.univ)

variable [IsDomain R] [DecidableEq R] (s : Smith.Strategy R) (c : J → ℚ≥0)

/-- Convert the computed product answer to the selected matrices of
Proposition 20.26 without changing its actual witnesses. -/
def completeMatrices : M.Output c :=
  match M.complete s c with
  | .inl a => .inl (M.matrixAnswers a)
  | .inr b => .inr (M.failureAt b Finset.univ)

/-- Exactly the impossible inputs return a local pair or false match
for the full selected matrices. -/
theorem completeMatrices_failure_iff :
    (∃ b, M.completeMatrices s c = .inr b) ↔ ¬ ∃ t, M.Good t := by
  constructor
  · rintro ⟨b, _⟩ h
    exact D.failure_not_sufficient _ _ b (M.exists_iff_univ.mp h)
  · intro h
    cases M.completeMatrices s c with
    | inl a => exact (h ⟨a.least, a.optimal.sufficient⟩).elim
    | inr b => exact ⟨b, rfl⟩

end Matrices

/-- Integer implementation of the optimization and counterexample
construction via the reduction and lattice solvers of Lemma 21.24. -/
def integerCompletion {D : Data ℤ I E} (M : Menu D J) (c : J → ℚ≥0) : M.Output c :=
  M.completeMatrices Smith.integerStrategy c

/-- Field implementation using Lemma 19.6, with equality obtained
from the supplied scalar zero test. -/
def fieldCompletion {K : Type r} [Field K] {D : Data K I E} (M : Menu D J)
    (zero : ∀ x : K, Decidable (x = 0)) (c : J → ℚ≥0) : M.Output c :=
  letI := eqOfZeroTest zero
  M.completeMatrices (Smith.fieldStrategy K) c

/-- Negative integer results certify nonexistence of a completion. -/
theorem integerCompletion_failure_iff {D : Data ℤ I E} (M : Menu D J) (c : J → ℚ≥0) :
    (∃ b, M.integerCompletion c = .inr b) ↔ ¬ ∃ t, M.Good t :=
  M.completeMatrices_failure_iff Smith.integerStrategy c

/-- Negative field results certify nonexistence with just the stated
effective inputs, including in positive characteristic. -/
theorem fieldCompletion_failure_iff {K : Type r} [Field K] {D : Data K I E} (M : Menu D J)
    (zero : ∀ x : K, Decidable (x = 0)) (c : J → ℚ≥0) :
    (∃ b, M.fieldCompletion zero c = .inr b) ↔ ¬ ∃ t, M.Good t := by
  letI := eqOfZeroTest zero
  exact M.completeMatrices_failure_iff (Smith.fieldStrategy K) c

end SHIGURE.LocalVisibility.Affine.Menu
