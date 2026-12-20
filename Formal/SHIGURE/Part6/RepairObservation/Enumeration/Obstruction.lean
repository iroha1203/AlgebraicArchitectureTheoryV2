import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Test
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Replay

/-! # Witnesses against arbitrary proposed answers

## Implementation notes

The finite enumeration in Proposition 21.9(5) detects failure already on
the full question set. For a general output relation, a bad fiber may
have all pairwise intersections nonempty. The obstruction is therefore
an input together with a procedure returning an indistinguishable
counterexample for *each* proposed answer. This also rules out adaptive
rules using repeated queries.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [∀ j, DecidableEq (A j)]

/-- Proposition 21.9(5). Refute a proposed output by searching the same fiber. -/
def refute (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (us : List U) (t : Finset J) (x : U) (z : Z) : Option U :=
  (fiber q us t x).find? fun y => decide (¬ valid y z)

variable {q : ∀ j, U → A j} {valid : U → Z → Prop} [∀ x, DecidablePred (valid x)]
variable {us : List U} {zs : List Z} {t : Finset J} {x y : U} {z : Z}

/-- Each returned row agrees on the questions and rejects the proposed answer. -/
theorem refute_some (rows : ∀ x, x ∈ us) (e : refute q valid us t x z = some y) :
    observe q (t : Set J) x = observe q t y ∧ ¬ valid y z := by
  rw [refute] at e
  have hy := List.find?_some e
  exact ⟨(mem_fiber rows).mp (List.mem_of_find?_eq_some e), of_decide_eq_true hy⟩

/-- A failed fiber test yields a counterexample for every output. -/
theorem failure_refutes (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (e : failure q valid us zs t = some x) (z : Z) :
    ∃ y, refute q valid us t x z = some y ∧
      observe q (t : Set J) x = observe q t y ∧ ¬ valid y z := by
  cases h : refute q valid us t x z with
  | some y => exact ⟨y, rfl, refute_some rows h⟩
  | none =>
    rw [refute, List.find?_eq_none] at h
    refine (failure_some rows all e ⟨z, fun y hy => ?_⟩).elim
    exact not_not.mp fun bad => h y ((mem_fiber rows).mpr hy) (decide_eq_true bad)

/-- Proposition 21.9(5). With all columns available a failed test
refutes every deterministic correct rule, irrespective of its cost. -/
theorem no_correct [DecidableEq J] {cols : List J} (columns : ∀ j, j ∈ cols)
    (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (e : failure q valid us zs cols.toFinset = some x) :
    ¬ ∃ r, Correct q valid r := by
  rintro ⟨r, hr⟩
  obtain ⟨js, z, run, _⟩ := hr x
  obtain ⟨y, _, eq, bad⟩ := failure_refutes rows all e z
  exact bad (hr.valid_of_agree run fun j _ =>
    observe_eq_iff.mp eq j (List.mem_toFinset.mpr (columns j)))

end SHIGURE.Query.Enumeration
