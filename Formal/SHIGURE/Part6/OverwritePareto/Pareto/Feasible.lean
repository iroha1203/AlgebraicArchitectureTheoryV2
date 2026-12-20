import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Procedures for a scope and a selected observation

## Implementation notes

Theorem 21.34 takes a decision and construction algorithm for each
scope and query set. A list gives an explicit order for receiving the
replies, and its underlying set is the static observation of §21.10.
The output type may depend on the chosen scope. For a fixed scope the
same decoder must operate on every input, using only the recorded
history. A missing decoder represents insufficiency. A missing result
of a constructed decoder can occur only off the actual input image.
-/

namespace SHIGURE.Overwrite.Pareto

open Query Query.Decision

universe u i w e z
variable {U : Type u} {J : Type i} {A : J → Type w} {S : Type e} {Z : S → Type z}

/-- Theorem 21.34. An effective search returns a decoder or reports
that the given schedule is insufficient in the indicated scope. -/
abbrev Solver (A : J → Type w) (Z : S → Type z) :=
  ∀ s : S, List J → Option (History A → Option (Z s))

/-- Theorem 21.34. Completeness and correctness required from the
per-scope procedure, including on an empty input family. -/
structure Solves [DecidableEq J] (q : ∀ j, U → A j) (valid : ∀ s, U → Z s → Prop)
    (oracle : Solver A Z) : Prop where
  /-- The negative result recognizes exactly the insufficient query sets. -/
  none_iff : ∀ s js, oracle s js = none ↔
    ¬ Selects (observe q (js.toFinset : Set J)) (valid s)
  /-- The returned decoder gives a valid answer on every realized history. -/
  sound : ∀ s js d, oracle s js = some d →
    ∀ x, ∃ z, d (record q x js) = some z ∧ valid s x z

/-- Theorem 21.34. The constructed witness stores its own scope, query
order and answer decoder. There is no unknown input field. -/
structure Plan (A : J → Type w) (Z : S → Type z) where
  /-- The selected scope. -/
  scope : S
  /-- An ordered schedule of the static observation. -/
  questions : List J
  /-- A function of the answers alone. -/
  finish : History A → Option (Z scope)

/-- Theorem 21.34. Ask the selected questions and actually return the decoded answer. -/
def Plan.rule (p : Plan A Z) : Rule A (Z p.scope) :=
  plan p.questions p.finish

variable [DecidableEq J]
variable {q : ∀ j, U → A j} {valid : ∀ s, U → Z s → Prop}
variable {oracle : Solver A Z} {p : Plan A Z}

/-- API for enumerating the positive branch of the supplied solver. -/
theorem Solves.some_iff (h : Solves q valid oracle) (s : S) (js : List J) :
    (∃ d, oracle s js = some d) ↔ Selects (observe q (js.toFinset : Set J)) (valid s) := by
  constructor
  · rintro ⟨d, e⟩
    by_contra hn
    cases e.symm.trans ((h.none_iff s js).mpr hn)
  · intro hs
    cases e : oracle s js with
    | none => exact ((h.none_iff s js).mp e hs).elim
    | some d => exact ⟨d, rfl⟩

/-- Theorem 21.34. A successful decoder yields a correct rule in the same
history model as the adaptive strategy of Theorem 21.32. -/
theorem Solves.correct (h : Solves q valid oracle)
    (e : oracle p.scope p.questions = some p.finish) :
    Correct q (valid p.scope) p.rule :=
  correct_plan (h.sound _ _ _ e)

/-- Theorem 21.34. Running the plan with the observation oracle terminates
within its explicit budget and returns an actual valid replacement or failure
answer. Every query in its list occurs, in the specified order. -/
theorem Solves.execute (h : Solves q valid oracle)
    (e : oracle p.scope p.questions = some p.finish) (x : U) :
    ∃ z, Runs q p.rule x [] p.questions z ∧
      Decision.execute p.rule (fun j => q j x) [] p.questions.length = some z ∧
      valid p.scope x z := by
  obtain ⟨z, out, hz⟩ := h.sound _ _ _ e x
  exact ⟨z, runs_plan out, execute_plan out, hz⟩

end SHIGURE.Overwrite.Pareto
