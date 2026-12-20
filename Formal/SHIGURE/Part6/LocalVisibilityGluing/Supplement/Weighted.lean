import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Minimum
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Search

/-! # Finite search for a minimum-cost completion

Theorem 20.25 and Proposition 20.26.

## Implementation notes

The enumeration and argument minimization reuse the static search of
Theorem 20.7. Its deduplicated sublists visit every candidate subset,
including the empty set. The test can be the table scan or the matrix
algorithm. The table test uses the supplied enumeration of each
patch and constructs all local solution families. The subset search
only calls the test. It needs no further enumeration of inputs.
-/

namespace SHIGURE.LocalVisibility.Supplement

open Query.Decision
open scoped NNRat
universe j
variable {J : Type j} [DecidableEq J] (P : Finset J → Prop) (test : DecidablePred P)
variable (js : List J) (c : J → ℚ≥0)

/-- Enumerate the sufficient subsets of the supplied candidate table. -/
def passing : List (Finset J) :=
  (schedules js (fun s => @decide (P s) (test s))).map List.toFinset

/-- Under coverage the enumeration gives exactly the sufficient sets. -/
theorem mem_passing (cover : ∀ j, j ∈ js) (s : Finset J) : s ∈ passing P test js ↔ P s := by
  rw [passing, List.mem_map]
  constructor
  · rintro ⟨l, h, rfl⟩
    exact of_decide_eq_true (inst := test l.toFinset) (mem_schedules_iff.mp h).2
  · intro h
    exact exists_schedule cover (test := fun t => @decide (P t) (test t))
      (s := s) ((@decide_eq_true_iff _ (test s)).mpr h)

/-- Return the minimum-score selection, or no result for an impossible problem. -/
def best : Option (Finset J) :=
  (cheapest js (fun s => @decide (P s) (test s)) (score c)).map List.toFinset

/-- The search returns no solution exactly in the absence of any sufficient set. -/
theorem best_none_iff (cover : ∀ j, j ∈ js) :
    best P test js c = none ↔ ¬ ∃ s, P s := by
  rw [best, Option.map_eq_none_iff]
  exact cheapest_eq_none_iff cover (fun s => @decide_eq_true_iff _ (test s)) _

/-- A returned choice simultaneously minimizes price and resolves price
ties in favor of the smallest sufficient cardinality. -/
theorem best_some (cover : ∀ j, j ∈ js) {s : Finset J}
    (h : best P test js c = some s) : Optimal P c s := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (cheapest_spec cover (P := P) (fun t => @decide_eq_true_iff _ (test t)) hl).2

/-- Eliminate the impossible branch when the complete selection passed. -/
def weighted (cover : ∀ j, j ∈ js) (pass : P js.toFinset) :
    {s : Finset J // Optimal P c s} :=
  match h : best P test js c with
  | some s => ⟨s, best_some P test js c cover h⟩
  | none => ((best_none_iff P test js c cover).mp h ⟨_, pass⟩).elim

end SHIGURE.LocalVisibility.Supplement
