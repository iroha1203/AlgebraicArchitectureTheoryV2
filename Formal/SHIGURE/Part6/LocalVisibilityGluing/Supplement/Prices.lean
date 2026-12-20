import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Search

/-! # Different minimal and cheapest selections

Numerical tests for the two constructions of Theorem 20.25.

## Implementation notes

Either of two readings resolves the only failure. The order of the
deletion test can leave the expensive one in place. Full enumeration
finds the cheaper option, and when both are free the two-element
superset still loses the cardinality comparison.
-/

namespace SHIGURE.LocalVisibility.Supplement.Prices

open scoped NNRat

/-- The failure can be resolved by either of the two candidates. -/
def enough (s : Finset Bool) : Prop := true ∈ s ∨ false ∈ s

/-- The two-entry finite test. -/
def test : DecidablePred enough :=
  fun s => inferInstanceAs (Decidable (true ∈ s ∨ false ∈ s))

/-- The first candidate in the deletion order is the cheaper one. -/
def price (j : Bool) : ℚ≥0 := if j then 0 else 1

/-- A deletion pass can keep the expensive reading. -/
theorem deletion : byDeletion enough test [true, false] = {false} := by decide

/-- Costs of the two outputs need not agree. -/
theorem different_costs : cost price {true} = 0 ∧ cost price {false} = 1 := by
  simp [cost, price]

/-- Coverage proof for the two candidate labels. -/
theorem cover : ∀ j : Bool, j ∈ [true, false] := by decide

/-- With either pricing scheme a feasible selection exists. -/
theorem has_result (c : Bool → ℚ≥0) : best enough test [true, false] c ≠ none :=
  fun h => (best_none_iff enough test _ c cover).mp h ⟨{true}, Or.inl (Finset.mem_singleton_self _)⟩

/-- Exhaustive price optimization on the same data chooses the cheaper reading. -/
theorem cheaper : best enough test [true, false] price = some {true} := by
  cases he : best enough test [true, false] price with
  | none => exact (has_result price he).elim
  | some s =>
    have ho := best_some enough test _ price cover he
    have ht : enough {true} := Or.inl (Finset.mem_singleton_self _)
    have hsub : {true} ⊆ s := by
      rcases ho.sufficient with h | h
      · exact Finset.singleton_subset_iff.mpr h
      · have hc := (cost_mono price (Finset.singleton_subset_iff.mpr h)).trans
          (ho.minimum_cost _ ht)
        rw [different_costs.2, different_costs.1] at hc
        exact (not_le_of_gt zero_lt_one hc).elim
    exact congrArg some (le_antisymm (ho.minimal.2 ht hsub) hsub)

/-- When all costs vanish, the passing superset is still excluded. -/
theorem free_tie :
    best enough test [true, false] (fun _ => 0) ≠ some {true, false} ∧
      best enough test [true, false] (fun _ => 0) ≠ none := by
  refine ⟨fun h => ?_, has_result _⟩
  have ho := best_some enough test _ (fun _ => 0) cover h
  have ht : enough {true} := Or.inl (Finset.mem_singleton_self _)
  exact (by decide : ¬ ({true, false} : Finset Bool) ⊆ {true}) (ho.minimal.2 ht (by decide))

/-- With no initial failure even a free reading is not selected. -/
theorem no_failure :
    best (fun _ => True) (fun _ => isTrue trivial) [true, false] (fun _ => 0) = some ∅ := by
  cases h : best (fun _ => True) (fun _ => isTrue trivial) [true, false] (fun _ => 0) with
  | none =>
    exact ((best_none_iff _ _ _ _ cover).mp h ⟨∅, trivial⟩).elim
  | some s =>
    have ho := best_some (fun _ => True) _ _ _ cover h
    exact congrArg some (ho.empty trivial).1

end SHIGURE.LocalVisibility.Supplement.Prices
