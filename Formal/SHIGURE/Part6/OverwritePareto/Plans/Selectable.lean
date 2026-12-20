import Formal.SHIGURE.Part6.OverwritePareto.Plans.Alignment
import Formal.SHIGURE.Part6.OverwritePareto.Network.CompileTable
import Formal.SHIGURE.Part6.RepairObservation.Plans.Schedule

/-! # Common assignments with a selectable overwrite set

## Implementation notes

Theorem 21.34, second class of inputs, starting at primitive operations.
We check the slope assumption on the given rows, so inconsistent input
matrices need no separate certificate. When the test passes, each
stacked system uses the same set and the same entries at all the rows
of one fiber. The solver may choose another set on a different fiber.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Pareto SHIGURE.Overwrite.Choice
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

/-- Compile the actual operations and construct the algorithm used by
the Pareto search. The arithmetic strategy can be field or integer reduction. -/
def withinScope : Solver A (fun _ : S => Output Values) :=
  if D.checkSlopes rows then
    tableSolver (D.physicalSolver key rows input σ) q us edges
  else fun _ => Correction.Effective.constant _ none

/-- On compatible faces the procedure runs the table solver on
every subset of the permitted edges. -/
theorem withinScope_aligned (h : D.checkSlopes rows = true) :
    D.withinScope key rows input σ q us edges =
      tableSolver (D.physicalSolver key rows input σ)
        q us edges := by
  rw [withinScope, if_pos h]

/-- A scope never changes the answer forced by a slope mismatch. -/
theorem withinScope_mismatch (h : D.checkSlopes rows ≠ true) (s : S) (js : List J) :
    D.withinScope key rows input σ q us edges s js = some (fun _ => some none) := by
  rw [withinScope, if_neg h]
  rfl

variable [IsDomain R]

/-- The table algorithm meets the complete criterion of Theorem 21.34
for the output relation of Definition 21.31, including impossibility. -/
theorem withinScope_spec (allRows : ∀ x, x ∈ us) :
    Solves q (fun s => valid (V := Values) Law (edges s).toFinset)
      (D.withinScope key rows input σ q us edges) := by
  by_cases h : D.checkSlopes rows = true
  · rw [D.withinScope_aligned key rows input σ q us edges h]
    exact D.physical_table key rows input ((D.checkSlopes_iff rows).mp h) σ q allRows edges
  · rw [withinScope, if_neg h]
    have hc (s : S) := Correction.Effective.decodes_constant q
      (valid (V := Values) Law (edges s).toFinset) none fun x => by
        rw [valid_none, mem_solv]
        exact fun ⟨K, _, ha⟩ => D.checkSlopes_failure rows h K (input x) ha
    exact ⟨fun s => (hc s).none_iff, fun s => (hc s).sound⟩

end SHIGURE.Ariadne.Network.Primitives
