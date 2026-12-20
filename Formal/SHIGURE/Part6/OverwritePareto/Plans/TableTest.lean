import Formal.SHIGURE.Part6.OverwritePareto.Plans.IntegerTable
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Executing the scope test on an integer input table

## Implementation notes

With no overwrite permitted, reading the input bit is necessary
and sufficient. In the larger scope the algorithm must locate a
common assignment for the two rows without a query. The obstruction
test uses the same physical solver and works on the repeated table.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel.Table

open Quiver Network Primitives SHIGURE.Overwrite.Choice Query Query.Decision
open scoped SHIGURE.Ariadne.Overwrite

/-- A repeated row in the finite input table. -/
def inputs := [false, true, true]

/-- Every possible input occurs. -/
theorem covered : ∀ x, x ∈ inputs := by decide

/-- The table contains one observation, the original bit. -/
def bit (_ : Unit) (x : Bool) := x

/-- Search for a common physical assignment on each observation fiber. -/
def search := network.withinScope key rows input Smith.integerStrategy bit inputs edges

/-- On the actual two rows, the two possible tags for the empty
designation exchange validity, including the concrete empty tuple. -/
theorem writes_pair :
    network.Writes ∅ (input false) (some 0) ∧ ¬ network.Writes ∅ (input true) (some 0) ∧
    network.Writes ∅ (input true) none ∧ ¬ network.Writes ∅ (input false) none := by
  have good := (unchanged false 0).mpr rfl
  have bad (a : Values ∅) : ¬ law ∅ true a :=
    fun h => Bool.noConfusion ((unchanged true a).mp h)
  refine ⟨(network.writes_some _ _ _).mpr good,
    fun h => bad _ ((network.writes_some _ _ _).mp h),
    (network.writes_none _ _).mpr ?_, fun h => (network.writes_none _ _).mp h ⟨0, good⟩⟩
  exact fun ⟨a, h⟩ => bad a h

/-- The full input table has no common output in the empty scope. -/
theorem rejected : search false [] = none := by
  apply ((network.withinScope_spec key rows input Smith.integerStrategy bit inputs edges
    covered).none_iff false []).mpr
  intro sel
  obtain ⟨z, hz⟩ := (selects_iff_common _ _).mp sel false
  exact must_read ⟨z, fun x => hz x (observe_eq_iff.mpr fun _ he => by simp at he)⟩

/-- The solver actually locates a failing row with a refutation for
every common answer, including the impossibility tag. -/
theorem rejected_row :
    ∃ x, network.failedRow key rows input Smith.integerStrategy bit inputs edges false [] =
      some x ∧ ∀ z, ∃ y, ¬ valid law (edges false).toFinset y z := by
  obtain ⟨x, hx, bad⟩ :=
    (network.withinScope_reject_iff key rows input Smith.integerStrategy bit inputs edges
      covered false []).mp rejected
  refine ⟨x, hx, fun z => ?_⟩
  obtain ⟨y, _, hy⟩ := bad z
  exact ⟨y, hy⟩

/-- The one question separates the rows needing different tags. -/
theorem distinguished : ∃ d, search false [()] = some d := by
  apply ((network.withinScope_spec key rows input Smith.integerStrategy bit inputs edges
    covered).some_iff false [()]).mpr
  apply (selects_iff_common _ _).mpr
  intro x
  obtain ⟨z, hz⟩ := exists_valid law (edges false).toFinset x
  refine ⟨z, fun y h => ?_⟩
  have e : x = y := observe_eq_iff.mp h () (by simp)
  exact e ▸ hz

/-- With both edges allowed, a single output now works without queries. -/
theorem shared : ∃ d, search true [] = some d :=
  ((network.withinScope_spec key rows input Smith.integerStrategy bit inputs edges covered).some_iff
    true []).mpr ⟨fun _ => some ⟨both, 0⟩, reset⟩

end SHIGURE.Ariadne.Overwrite.FiniteParallel.Table
