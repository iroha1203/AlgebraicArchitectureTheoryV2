import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Generated

/-! # Returning a program or two indistinguishable inputs

## Implementation notes

Proposition 21.9 and Theorem 21.25 use the all-column test on the
negative branch. The proof that a pair exists is erased. The data
are obtained by executing the test, with no default value and no
decidability requirement on a space of programs.
-/

namespace SHIGURE.Correction.Effective

open Query.Decision

variable {V Z : Type*} {J : Type*} {A : J → Type*}
  (program : Option (List J × Rule A Z)) (pair : Unit → Option (V × V))

/-- Return the compiled program, or execute the failure test and return
the two coordinates of its counterexample. -/
def outcome (fail : program = none → ∃ v u, pair () = some (v, u)) :
    (V × V) ⊕ (List J × Rule A Z) :=
  match program with
  | some p => .inr p
  | none => .inl ((pair ()).get (by
    obtain ⟨v, u, e⟩ := fail rfl
    exact Option.isSome_iff_exists.mpr ⟨_, e⟩))

variable (fail : program = none → ∃ v u, pair () = some (v, u))

/-- Positive results carry the precise program returned by the compiler. -/
theorem outcome_positive (p : List J × Rule A Z) :
    outcome program pair fail = .inr p ↔ program = some p := by
  cases program <;> simp [outcome]

/-- A returned pair comes from the failed program search and from
the executed all-column test, and conversely. -/
theorem outcome_negative (x : V × V) :
    outcome program pair fail = .inl x ↔ program = none ∧ pair () = some x := by
  cases program with
  | some _ => simp [outcome]
  | none =>
    obtain ⟨v, u, e⟩ := fail rfl
    simp [outcome, e]

end SHIGURE.Correction.Effective
