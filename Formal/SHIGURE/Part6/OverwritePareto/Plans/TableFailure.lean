import Formal.SHIGURE.Part6.OverwritePareto.Plans.Selectable

/-! # Physical obstruction rows when the set can be selected

## Implementation notes

In the second input class of Theorem 21.34 the output includes the
edge set. A pair of inputs need not expose the lack of a common
result. The negative computation returns a row whose observation
fiber defeats every assignment, possibly at different rows for
different assignments.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Choice Query Query.Decision
universe u w t r s
variable {R : Type u} [CommRing R] {n d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R (Fin n → R) (Fin d → R) W)
  {B U J S : Type*} [LinearOrder B] (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d)
  (input : U → Fin n → R) [DecidableEq R] (σ : Smith.Strategy R)
  {A : J → Type*} [DecidableEq J] [∀ j, DecidableEq (A j)] (q : ∀ j, U → A j)
  (us : List U) (edges : S → List (Edge V))

local notation "Values" => (fun K : Finset (Edge V) => {e // e ∈ K} → Fin d → R)
local notation "Law" => (fun K x a => D.Laws K a (input x))

/-- Compute an observation fiber with no common answer when one exists. -/
def failedRow (s : S) (js : List J) : Option U :=
  if D.checkSlopes rows then
    obstruction (D.physicalSolver key rows input σ)
      q us (subsets (edges s)) js
  else none

variable [IsDomain R]

/-- A returned row refutes all sets and answers for its fiber. All
rejected tests have such a row, including tests using every question. -/
theorem withinScope_reject_iff (allRows : ∀ x, x ∈ us) (s : S) (js : List J) :
    D.withinScope key rows input σ q us edges s js = none ↔
      ∃ x, D.failedRow key rows input σ q us edges s js = some x ∧
        ∀ z, ∃ y, observe q (js.toFinset : Set J) x = observe q js.toFinset y ∧
          ¬ valid (V := Values) Law (edges s).toFinset y z := by
  by_cases h : D.checkSlopes rows = true
  · rw [D.withinScope_aligned key rows input σ q us edges h, failedRow, if_pos h]
    exact tableSolver_reject_iff
      (D.physicalSolver_spec key rows input ((D.checkSlopes_iff rows).mp h) σ) q allRows edges s js
  · rw [D.withinScope_mismatch key rows input σ q us edges h, failedRow, if_neg h]
    simp

end SHIGURE.Ariadne.Network.Primitives
