import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Decoders computed for a fixed query schedule

## Implementation notes

Proposition 21.9 and Theorem 21.25 test kernel inclusions by matrix
operations. Their representative solvers can supply an answer decoder
for each passing list. Theorem 21.34 uses exactly this interface at a
fixed scope. The decoder sees only a history, and is allowed to be
undefined off the image of actual observations. The hidden input and
validity relation occur only in its specification.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- A test returning an executable decoder for each passing schedule. -/
abbrev Decoder {J : Type v} (A : J → Type w) (Z : Type z) :=
  List J → Option (History A → Option Z)

/-- Proposition 21.9 and Theorem 21.34. The two obligations on a procedure
for constructing the decoder, for one fixed scope. -/
structure Decodes [DecidableEq J] (q : ∀ j, U → A j)
    (valid : U → Z → Prop) (oracle : Decoder A Z) : Prop where
  /-- Rejection detects exactly the insufficient static observations. -/
  none_iff : ∀ js, oracle js = none ↔ ¬ Selects (observe q (js.toFinset : Set J)) valid
  /-- On a realizable history the supplied decoder terminates with a valid output. -/
  sound : ∀ js d, oracle js = some d →
    ∀ x, ∃ z, d (record q x js) = some z ∧ valid x z

variable [DecidableEq J]
variable {q : ∀ j, U → A j} {valid : U → Z → Prop} {oracle : Decoder A Z}
variable {js : List J} {d : History A → Option Z}

/-- The positive test is equivalent to static sufficiency. -/
theorem Decodes.some_iff (h : Decodes q valid oracle) (js : List J) :
    (∃ d, oracle js = some d) ↔ Selects (observe q (js.toFinset : Set J)) valid := by
  constructor
  · rintro ⟨d, e⟩
    by_contra hn
    cases e.symm.trans ((h.none_iff js).mpr hn)
  · intro sel
    cases e : oracle js with
    | none => exact ((h.none_iff js).mp e sel).elim
    | some d => exact ⟨d, rfl⟩

/-- Boolean form of the static test, independent of answer equality. -/
theorem Decodes.isSome_iff (h : Decodes q valid oracle) (js : List J) :
    (oracle js).isSome ↔ Selects (observe q (js.toFinset : Set J)) valid :=
  Option.isSome_iff_exists.trans (h.some_iff js)

/-- A passing schedule and the decoder returned for it give a correct rule. -/
theorem Decodes.correct_plan (h : Decodes q valid oracle) (e : oracle js = some d) :
    Correct q valid (plan js d) :=
  Decision.correct_plan (h.sound js d e)

/-- The rule reads every selected observation in order and computes its
valid answer within exactly that budget on an actual input. -/
theorem Decodes.runs_plan (h : Decodes q valid oracle) (e : oracle js = some d) (x : U) :
    ∃ z, Runs q (plan js d) x [] js z ∧
      execute (plan js d) (fun j => q j x) [] js.length = some z ∧ valid x z := by
  obtain ⟨z, out, hz⟩ := h.sound js d e x
  exact ⟨z, Decision.runs_plan out, execute_plan out, hz⟩

end SHIGURE.Query.Enumeration
