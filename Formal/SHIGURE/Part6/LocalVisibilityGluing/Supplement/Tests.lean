import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Examples
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Prices

/-! # Necessary conditions on shared copies and on costs

Tests of Setting 20.24 and Theorem 20.25.

## Implementation notes

We keep the Boolean patches and their actual shared coordinate fixed.
Suppressing the local copies makes extraction impossible. A separate
price example distinguishes deletion minimality from optimality.
-/

namespace SHIGURE.LocalVisibility.Supplement

namespace Examples

/-- The faulty version of the added reading omits both endpoint copies. -/
abbrev missingCopies : Menu shared Unit where
  initial := silent
  extra _ := { sharedBit with localValue := fun _ => Unit, r := fun _ _ => () }

/-- Unlike `available`, the shared coordinate cannot be recovered from
the two constant local publications. -/
theorem unavailable : ¬ missingCopies.Available := by
  intro h
  obtain ⟨f, _, hf, _⟩ := h.2 () ()
  have h₀ : false = f () := congrFun hf false
  have h₁ : true = f () := congrFun hf true
  exact Bool.false_ne_true (h₀.trans h₁.symm)

/-- Without endpoint copies a formerly hidden pair stays hidden. -/
theorem missing_pair : ¬ missingCopies.Sufficient eval ok {()} := by
  intro h
  obtain ⟨j, _, hj⟩ := (missingCopies.sufficient_iff_separates eval ok _).mp h (.inl pair)
  exact hj rfl

/-- Repeating a candidate at a patch does not give a failure. -/
theorem equal_pair : ¬ menu.pairFails eval false (true, true) := fun h => h.2 rfl

/-- A family already in actual agreement is never a false public match. -/
theorem equal_family :
    ¬ menu.familyFails eval ok (fun _ => ⟨false, Set.mem_univ _⟩) :=
  fun h => h.2 fun _ => rfl

end Examples

namespace Prices

/-- Omitting both readings leaves the failure unresolved. -/
theorem empty_fails : ¬ enough ∅ := by simp [enough]

/-- The two singleton selections give opposite answers to optimality.
The more expensive singleton nevertheless passes the deletion test. -/
theorem optimal_pair :
    Optimal enough price {true} ∧ ¬ Optimal enough price {false} ∧
      Minimal enough {false} := by
  refine ⟨best_some enough test _ price cover cheaper, fun h => ?_, ?_⟩
  · have hc := h.minimum_cost {true} (Or.inl (Finset.mem_singleton_self _))
    rw [different_costs.2, different_costs.1] at hc
    exact (not_le_of_gt zero_lt_one) hc
  · refine ⟨Or.inr (Finset.mem_singleton_self _), ?_⟩
    rintro t (ht | ht) hsub
    · exact (by decide : true ∉ ({false} : Finset Bool)) (hsub ht) |>.elim
    · exact Finset.singleton_subset_iff.mpr ht

end Prices
end SHIGURE.LocalVisibility.Supplement
