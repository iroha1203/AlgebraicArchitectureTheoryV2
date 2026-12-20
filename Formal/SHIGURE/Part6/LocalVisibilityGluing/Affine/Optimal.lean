import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Algorithm
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Monotone
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Search

/-! # Enumerating and optimizing affine completions

Proposition 20.26, the finite algorithm built from the matrix input.

## Implementation notes

The input order enumerates just the finite menu. Candidate vectors
and local solutions are handled by elimination, including the branches
with empty local or public solution sets. The same test is used at
each selection for greedy deletion and for ranked exhaustive search.
-/

namespace SHIGURE.LocalVisibility.Affine.Menu

open scoped NNRat
universe r i d j
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {I : Type i} [Fintype I] [LinearOrder I] {E : Type d} [Fintype E] [LinearOrder E]
variable {J : Type j} [Fintype J] [LinearOrder J] {D : Data R I E}
variable (M : Menu D J) (s : Smith.Strategy R)

/-- The matrix procedure supplies the effective test required by the
completion algorithm of Theorem 20.25, even on infinite input families. -/
def selectionCheck : M.toMenu.Check D.e (fun _ => {0}) :=
  fun t =>
    match D.check s (M.localMatrix t) (M.sharedMatrix t) with
    | .inl h => .inl ((M.good_iff_sufficient t).mp h)
    | .inr b => .inr (M.residualOfFailure t b)

/-- Enumerate the sufficient choices by the selected matrix test. -/
def allPassing : List (Finset J) :=
  Supplement.passing M.Good (fun t => D.decision s (M.localMatrix t) (M.sharedMatrix t))
    (Finset.univ.sort (· ≤ ·))

/-- This finite list consists exactly of the sufficient matrix choices. -/
theorem mem_allPassing (t : Finset J) : t ∈ M.allPassing s ↔ M.Good t :=
  Supplement.mem_passing M.Good
    (fun u => D.decision s (M.localMatrix u) (M.sharedMatrix u))
    (Finset.univ.sort (· ≤ ·)) (fun _ => by simp) t

/-- Its contents correspond to all sufficient products of Setting 20.24. -/
theorem mem_allPassing_iff_product (t : Finset J) :
    t ∈ M.allPassing s ↔ M.toMenu.Sufficient D.e (fun _ => {0}) t :=
  (M.mem_allPassing s t).trans (M.good_iff_sufficient t)

variable (c : J → ℚ≥0)

/-- Proposition 20.26. Run both optimizers or return an initial pair or
tuple that survives every permitted matrix addition. -/
def complete :
    Supplement.Completions (M.toMenu.Sufficient D.e (fun _ => {0})) c ⊕
      M.toMenu.Obstruction D.e (fun _ => {0}) :=
  M.toMenu.solve D.e _ (M.selectionCheck s) (Finset.univ.sort (· ≤ ·)) (fun _ => by simp) c

/-- A positive output exists exactly when at least one choice passes
the simultaneous tests on the original matrix families. -/
theorem complete_success_iff :
    (∃ a, M.complete s c = .inl a) ↔ ∃ t, M.Good t := by
  rw [complete, Supplement.Menu.solve_success_iff]
  exact exists_congr fun t => (M.good_iff_sufficient t).symm

/-- The algorithm returns a persistent failure precisely when the
full selected matrices already fail. -/
theorem complete_failure_iff :
    (∃ b, M.complete s c = .inr b) ↔ ¬ M.Good Finset.univ := by
  rw [complete, Supplement.Menu.solve_failure_iff, ← M.exists_iff_univ]
  exact not_congr (exists_congr fun t => (M.good_iff_sufficient t).symm)

end SHIGURE.LocalVisibility.Affine.Menu
