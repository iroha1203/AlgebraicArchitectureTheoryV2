import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Execution
import Mathlib.Data.Finset.Dedup

/-! # Replaying an adaptive execution

## Implementation notes

The lower bounds in §§20.4, 21.4 and 21.10 use a single run. The rule can
depend on the entire past, so the induction carries the same initial history
into both executions. Only after replay do we discard order and repetitions
to express a necessary condition on a finite set of queries.
-/

namespace SHIGURE.Query.Decision

universe u v w z
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}
variable {q : ∀ j : J, U → A j} {r : Rule A Z} {valid : U → Z → Prop}
variable {x y : U} {h : History A} {js : List J} {z : Z}

/-- §§20.4, 21.4. Equal replies to the questions on one input's run
reproduce that run with the same answer on the second input. -/
theorem Runs.replay (e : Runs q r x h js z) (agree : ∀ j ∈ js, q j x = q j y) :
    Runs q r y h js z := by
  induction e with
  | stop d => exact .stop d
  | @ask h j js z d _ ih =>
    refine .ask d ?_
    rw [← agree j List.mem_cons_self]
    exact ih (fun k hk => agree k (List.mem_cons_of_mem _ hk))

/-- §§20.4, 21.4. The final answer is valid throughout this run's fiber,
even if different inputs normally require different numbers of queries. -/
theorem Correct.valid_of_agree (hc : Correct q valid r) (e : Runs q r x [] js z)
    (agree : ∀ j ∈ js, q j x = q j y) : valid y z :=
  hc.valid_of_runs (e.replay agree)

/-- API for the lower bound in the notation of product observations.
The classical decidability instance is used only to forget repeats in a proof. -/
theorem Correct.valid_of_observe_eq [DecidableEq J] (hc : Correct q valid r)
    (e : Runs q r x [] js z) (agree : observe q (js.toFinset : Set J) x =
      observe q (js.toFinset : Set J) y) : valid y z :=
  hc.valid_of_agree e (fun j hj => observe_eq_iff.mp agree j (List.mem_toFinset.mpr hj))

/-- API for a benchmark input as in Theorems 20.7, 21.6, 21.21 and 21.23.
The concrete necessary condition only needs one answer working on its fiber. -/
theorem Correct.forces [DecidableEq J] (hc : Correct q valid r)
    (e : Runs q r x [] js z) (P : Finset J → Prop)
    (lower : ∀ (s : Finset J) t, (∀ y, observe q (s : Set J) x = observe q s y →
      valid y t) → P s) : P js.toFinset :=
  lower _ z (fun _ agree => hc.valid_of_observe_eq e agree)

/-- §20.4. Two inputs with indistinguishable replies and no common output
already preclude every correct rule. -/
theorem no_correct_of_indistinguishable (agree : ∀ j, q j x = q j y)
    (bad : ∀ z, valid x z → ¬ valid y z) : ¬ ∃ r, Correct q valid r := by
  rintro ⟨r, hc⟩
  obtain ⟨js, z, e, hz⟩ := hc x
  exact bad z hz (hc.valid_of_agree e (fun j _ => agree j))

end SHIGURE.Query.Decision
