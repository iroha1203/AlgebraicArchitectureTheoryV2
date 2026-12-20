import Formal.SHIGURE.Part6.RepairObservation.Selected.Queries
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count

/-! # Two queries with an adaptive second index

## Implementation notes

The rule for Proposition 21.16 inspects a typed previous reply to
choose its next operation. Its validity is proved by constructing
a complete run for every actual input. The separate lower bound
applies to arbitrary correct rules with unrestricted repetitions.
-/

namespace SHIGURE.Query.Selected

open Decision

variable {m : ℕ}

/-- Proposition 21.16. Read the selector, then the indicated bit,
then return the zero test. -/
def strategy (m : ℕ) : Rule (Reply (m := m)) Bool
  | [] => some (.inl none)
  | ⟨none, i⟩ :: _ => some (.inl (some i))
  | ⟨some _, b⟩ :: _ => some (.inr (zeroTest b))

/-- The actual run selects its second question from the first answer. -/
theorem strategy_runs (x : Input m) :
    Runs read (strategy m) x [] [none, some x.1] (decide (x.2 x.1 = 0)) :=
  .ask rfl (.ask rfl (.stop rfl))

/-- Proposition 21.16. The rule terminates correctly on every input. -/
theorem correct_strategy (m : ℕ) : Correct read valid (strategy m) :=
  fun x => ⟨_, _, strategy_runs x, valid_decide x⟩

/-- Execution can use the answer oracle alone and a budget of two questions. -/
theorem execute_strategy (x : Input m) :
    execute (strategy m) (fun j => read j x) [] 2 = some (decide (x.2 x.1 = 0)) :=
  (strategy_runs x).execute_eq le_rfl

/-- Proposition 21.16, lower bound. Replaying an arbitrary correct run
on each candidate with the same replies forces both particular questions. -/
theorem run_forces (hm : 2 ≤ m) (i : Fin m) {r : Rule (Reply (m := m)) Bool}
    (hc : Correct read valid r) {js : List (Question m)} {z : Bool}
    (run : Runs read r (base i) [] js z) :
    ({none, some i} : Finset (Question m)) ⊆ js.toFinset := by
  obtain ⟨hs, hi⟩ := forced_pair hm i (s := js.toFinset) (z := z)
    (fun _ h => hc.valid_of_observe_eq run h)
  intro j hj
  rcases Finset.mem_insert.mp hj with h | h
  · exact h.symm ▸ hs
  · exact (Finset.mem_singleton.mp h).symm ▸ hi

/-- Proposition 21.16. No zero- or one-query procedure can be correct,
regardless of which question it asks first. -/
theorem run_length (hm : 2 ≤ m) (i : Fin m) {r : Rule (Reply (m := m)) Bool}
    (hc : Correct read valid r) {js : List (Question m)} {z : Bool}
    (run : Runs read r (base i) [] js z) : 2 ≤ js.length := by
  have h := (Finset.card_le_card (run_forces hm i hc run)).trans (List.toFinset_card_le js)
  simpa only [Finset.card_pair (show none ≠ some i by simp)] using h

/-- Proposition 21.16. The exact optimal adaptive worst count. -/
theorem adaptive_eq (hm : 2 ≤ m) :
    adaptiveCount (read (m := m)) valid = 2 := by
  apply le_antisymm
  · exact adaptiveCount_le_of_runs (strategy m) fun x =>
      ⟨_, _, strategy_runs x, valid_decide x, le_rfl⟩
  · apply le_adaptiveCount
    intro r hc
    let i : Fin m := ⟨1, hm⟩
    obtain ⟨_, _, run, _⟩ := hc (base i)
    exact (ENat.coe_le_coe.mpr (run_length hm i hc run)).trans run.length_le_worstCount

end SHIGURE.Query.Selected
