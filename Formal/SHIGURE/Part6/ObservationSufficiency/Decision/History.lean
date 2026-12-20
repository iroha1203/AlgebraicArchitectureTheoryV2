import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization

/-! # Deterministic queries with heterogeneous replies

Theorems 20.7 and 21.6 and Setting 21.19. The input type can be the fiber
of the information known before querying. Outputs may be unique, as for
a membership test, or related to the input by a validity condition.

## Implementation notes

A history stores the latest reply first, so extending a history is a single
`cons`. A run records the questions in execution order, including repeats.
The inductive relation describes finite executions of a rule, without a
uniform bound on their length. A finite tree would impose such a bound on
infinitely many inputs. The rule can leave impossible histories undefined
to allow even the empty input, query and output types simultaneously.
A run can never pass through an undefined instruction.
-/

namespace SHIGURE.Query.Decision

universe u v w z
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}

/-- §21.10. Exact answers at the selected indices, also for infinite selections. -/
def observe (q : ∀ j : J, U → A j) (s : Set J) (x : U) : ∀ j : s, A j.val :=
  fun j => q j.val x

/-- API for translating equality of the product observation into individual replies. -/
theorem observe_eq_iff {q : ∀ j : J, U → A j} {s : Set J} {x y : U} :
    observe q s x = observe q s y ↔ ∀ j ∈ s, q j x = q j y :=
  ⟨fun e j hj => congrFun e ⟨j, hj⟩, fun h => funext fun j => h j.val j.property⟩

/-- §20.4. Each query index specifies the type of its recorded answer. -/
abbrev History (A : J → Type w) := List (Sigma A)

/-- §20.4. A defined instruction either asks for an index or returns a final output. -/
abbrev Rule (A : J → Type w) (Z : Type z) := History A → Option (J ⊕ Z)

/-- §20.4. A terminating execution starts in the given history, obtains each
reply from the same input and returns the answer specified by the rule. -/
inductive Runs (q : ∀ j : J, U → A j) (r : Rule A Z) (x : U) :
    History A → List J → Z → Prop where
  /-- A final instruction has no further queries. -/
  | stop {h z} : r h = some (.inr z) → Runs q r x h [] z
  /-- The next history contains the actual reply. The step costs one query. -/
  | ask {h j js z} : r h = some (.inl j) →
      Runs q r x (⟨j, q j x⟩ :: h) js z → Runs q r x h (j :: js) z

/-- API for the final instruction of an execution. -/
theorem runs_nil_iff {q : ∀ j : J, U → A j} {r : Rule A Z} {x : U}
    {h : History A} {z : Z} : Runs q r x h [] z ↔ r h = some (.inr z) :=
  ⟨fun e => by cases e with | stop h => exact h, Runs.stop⟩

/-- API for taking the first step of a nonempty execution. -/
theorem runs_cons_iff {q : ∀ j : J, U → A j} {r : Rule A Z} {x : U}
    {h : History A} {j : J} {js : List J} {z : Z} :
    Runs q r x h (j :: js) z ↔
      r h = some (.inl j) ∧ Runs q r x (⟨j, q j x⟩ :: h) js z :=
  ⟨fun e => by cases e with | ask a b => exact ⟨a, b⟩, fun e => Runs.ask e.1 e.2⟩

/-- §§20.4, 21.4. Every actual input must produce a finite, valid answer.
The witness length depends on the input. -/
def Correct (q : ∀ j : J, U → A j) (valid : U → Z → Prop) (r : Rule A Z) : Prop :=
  ∀ x, ∃ js z, Runs q r x [] js z ∧ valid x z

/-- API for reusing an unchanged rule when all valid outputs are preserved,
as in Theorem 21.32. -/
theorem Correct.mono {q : ∀ j : J, U → A j} {valid valid' : U → Z → Prop}
    {r : Rule A Z} (h : Correct q valid r) (hp : ∀ x z, valid x z → valid' x z) :
    Correct q valid' r := by
  intro x
  obtain ⟨js, z, e, hz⟩ := h x
  exact ⟨js, z, e, hp x z hz⟩

end SHIGURE.Query.Decision
