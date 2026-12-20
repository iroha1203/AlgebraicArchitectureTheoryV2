import Formal.SHIGURE.Part6.RepairObservation.Selected.Minimum

/-! # Concrete inputs for the selected-bit law

## Implementation notes

The two inputs of Proposition 21.16 use the same bit table with
opposite selections. They witness opposite repair and decision
outcomes. A single-position example checks the need for the given
lower bound on the number of names.
-/

namespace SHIGURE.Query.Selected.Examples

open Decision

/-- Table with zero at the first position and one at the second. -/
def first : Input 2 := base 0

/-- The same table, selecting the other position. -/
def second : Input 2 := changedIndex 0 1

/-- Proposition 21.16. The single law accepts the first choice and
rejects the second. Only the first input has an identity repair. -/
theorem repair_pair :
    (equation 2).Holds (realize first) ∧ ¬ (equation 2).Holds (realize second) ∧
      Nonempty (Repairs first) ∧ IsEmpty (Repairs second) := by
  rw [equation_iff, equation_iff, repairs_iff, empty_repairs_iff]
  decide

/-- These two primitive inputs give opposite answer validity conditions. -/
theorem validity_pair :
    valid first true ∧ ¬ valid second true ∧ valid second false ∧ ¬ valid first false := by
  simp only [valid_iff]
  decide

/-- The adaptive decoder actually evaluates the two different positions. -/
theorem adaptive_pair :
    execute (strategy 2) (fun j => read j first) [] 2 = some true ∧
      execute (strategy 2) (fun j => read j second) [] 2 = some false := by
  rw [execute_strategy, execute_strategy]
  decide

/-- The full fixed schedule also succeeds, but reads all three values. -/
theorem static_pair :
    execute (plan (schedule 2) finish) (fun j => read j first) [] 3 = some true ∧
      execute (plan (schedule 2) finish) (fun j => read j second) [] 3 = some false := by
  rw [show 3 = (schedule 2).length from (schedule_length 2).symm,
    execute_plan (finish_record first), execute_plan (finish_record second)]
  decide

/-- The smallest instance of Proposition 21.16 exhibits the strict gap. -/
theorem two_bits :
    adaptiveCount (read (m := 2)) valid = 2 ∧ staticCount (read (m := 2)) valid = 3 :=
  ⟨adaptive_eq le_rfl, static_eq le_rfl⟩

/-- Below the stated threshold there is no choice of selector. The only
bit query then suffices even without the selector query. -/
theorem one_bit : Selects (observe read ({some 0} : Set (Question 1))) valid := by
  rw [selects_iff_common]
  intro x
  refine ⟨decide (x.2 x.1 = 0), fun y eq => ?_⟩
  have h : x.2 0 = y.2 0 := observe_eq_iff.mp eq (some 0) (Set.mem_singleton _)
  rw [valid_iff, decide_eq_true_eq, Subsingleton.elim x.1 0, Subsingleton.elim y.1 0, h]

end SHIGURE.Query.Selected.Examples
