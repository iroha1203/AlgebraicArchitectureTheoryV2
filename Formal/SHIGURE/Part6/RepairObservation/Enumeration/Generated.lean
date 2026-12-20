import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Schedule

/-! # Compiling a minimum schedule into an actual procedure

## Implementation notes

In Proposition 21.9 and Theorem 21.25 the inputs to the compiler are
a decoder constructor and an explicit list of queries. The semantics
of the unknown input and allowed outputs enter only in correctness
proofs. Failure on all questions also excludes adaptive strategies,
since their replies could be replayed on an entire observation fiber.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq J]

/-- Compile the first successful schedule and its decoder into a rule.
Rejection is represented by a missing rule, independently of any
exceptional values in the output type. -/
def generate (oracle : Decoder A Z) (cols : List J) : Option (List J × Rule A Z) :=
  (schedule oracle cols).map fun p => (p.1, plan p.1 p.2)

variable {q : ∀ j, U → A j} {valid : U → Z → Prop} {oracle : Decoder A Z}
  {cols js : List J} {r : Rule A Z}

/-- Compilation preserves the success or failure of the schedule search. -/
theorem generate_none_iff :
    generate oracle cols = none ↔ schedule oracle cols = none :=
  Option.map_eq_none_iff

/-- API recovering the exact schedule and the decoder used by the rule. -/
theorem generate_some (e : generate oracle cols = some (js, r)) :
    ∃ d, schedule oracle cols = some (js, d) ∧ r = plan js d := by
  obtain ⟨⟨ks, d⟩, ok, eq⟩ := Option.map_eq_some_iff.mp e
  cases eq
  exact ⟨d, ok, rfl⟩

/-- A successful rule is built from the decoder for its own list.
This fact needs no correctness or coverage assumption. -/
theorem generated (e : generate oracle cols = some (js, r)) :
    ∃ d, oracle js = some d ∧ r = plan js d := by
  obtain ⟨d, ok, eq⟩ := generate_some e
  exact ⟨d, (schedule_some ok).2, eq⟩

/-- The compiled procedure is correct on every actual input. -/
theorem Decodes.correct (h : Decodes q valid oracle)
    (e : generate oracle cols = some (js, r)) : Correct q valid r := by
  obtain ⟨d, ok, rfl⟩ := generated e
  exact h.correct_plan ok

/-- Every execution reads the reported list and the budgeted oracle
interpreter computes the same valid answer. -/
theorem Decodes.runs (h : Decodes q valid oracle)
    (e : generate oracle cols = some (js, r)) (x : U) :
    ∃ z, Runs q r x [] js z ∧ execute r (fun j => q j x) [] js.length = some z ∧
      valid x z := by
  obtain ⟨d, ok, rfl⟩ := generated e
  exact h.runs_plan ok x

/-- Proposition 21.9 and Theorem 21.25. On a complete query table the
returned finite set is sufficient and its size is least possible. -/
theorem Decodes.minimum (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : generate oracle cols = some (js, r)) :
    js.Nodup ∧ Selects (observe q (js.toFinset : Set J)) valid ∧
      ∀ t : Finset J, Selects (observe q (t : Set J)) valid → js.length ≤ t.card := by
  obtain ⟨d, ok, _⟩ := generate_some e
  exact h.schedule_minimum columns ok

/-- The failed search leaves no finite sufficient set. -/
theorem Decodes.none_iff_no_set (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols) :
    generate oracle cols = none ↔ ¬ ∃ t : Finset J, Selects (observe q (t : Set J)) valid :=
  generate_none_iff.trans (h.schedule_none_iff columns)

/-- Proposition 21.9 and Theorem 21.25. The original full list fails,
so the particular kernel-test solver can now construct its witness. -/
theorem Decodes.failure (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : generate oracle cols = none) : oracle cols = none :=
  (h.none_iff cols).mpr fun sel => (h.none_iff_no_set columns).mp e ⟨_, sel⟩

/-- Failure on the full list refutes even an arbitrary correct adaptive rule. -/
theorem Decodes.no_correct (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : oracle cols = none) : ¬ ∃ r, Correct q valid r := by
  rintro ⟨r, hr⟩
  apply (h.none_iff cols).mp e
  apply (selects_iff_common _ _).mpr
  intro x
  obtain ⟨ks, z, run, _⟩ := hr x
  exact ⟨z, fun y eq => hr.valid_of_agree run fun j _ =>
    observe_eq_iff.mp eq j (List.mem_toFinset.mpr (columns j))⟩

/-- The negative result detects exactly the absence of correct rules. -/
theorem Decodes.failure_iff (h : Decodes q valid oracle) (columns : ∀ j, j ∈ cols) :
    generate oracle cols = none ↔ ¬ ∃ r, Correct q valid r := by
  refine ⟨fun e => h.no_correct columns (h.failure columns e), fun bad => ?_⟩
  cases e : generate oracle cols with
  | none => rfl
  | some p => exact (bad ⟨p.2, h.correct e⟩).elim

end SHIGURE.Query.Enumeration
