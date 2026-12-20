import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.History

/-! # Determinism and evaluation of histories

## Implementation notes

Theorems 20.7 and 21.6 require a stopping argument for each input. The
relation `Runs` has no global fuel parameter. The separate executable
interpreter uses a finite budget and accesses the input only through an
oracle supplying answers. Its correspondence to `Runs` identifies a
sufficient budget for the finite procedures in §20.4.
-/

namespace SHIGURE.Query.Decision

universe u v w z
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}
variable {q : ∀ j : J, U → A j} {r r' : Rule A Z} {valid : U → Z → Prop}
variable {x : U} {h : History A} {js ks : List J} {z t : Z}

/-- §20.4. For a fixed starting history and input, the rule determines
both the full list of questions and the final answer. -/
theorem Runs.unique (e : Runs q r x h js z) (e' : Runs q r x h ks t) :
    js = ks ∧ z = t := by
  induction e generalizing ks with
  | stop d =>
    cases e' with
    | stop d' => exact ⟨rfl, Sum.inr.inj (Option.some.inj (d.symm.trans d'))⟩
    | ask d' _ => cases Option.some.inj (d.symm.trans d')
  | ask d _ ih =>
    cases e' with
    | stop d' => cases Option.some.inj (d.symm.trans d')
    | ask d' e' =>
      cases Sum.inl.inj (Option.some.inj (d.symm.trans d'))
      obtain ⟨rfl, he⟩ := ih e'
      exact ⟨rfl, he⟩

/-- API for using correctness on any specific execution from the empty history. -/
theorem Correct.valid_of_runs (hc : Correct q valid r) (e : Runs q r x [] js z) : valid x z := by
  obtain ⟨_, _, e', hz⟩ := hc x
  exact (e'.unique e).2 ▸ hz

/-- API for filling in instructions at histories outside a terminating run. -/
theorem Runs.extend (e : Runs q r x h js z)
    (ext : ∀ a d, r a = some d → r' a = some d) : Runs q r' x h js z := by
  induction e with
  | stop d => exact .stop (ext _ _ d)
  | ask d _ ih => exact .ask (ext _ _ d) ih

/-- §20.4. Give the usual total history function by filling in an arbitrary
output at undefined instructions. -/
def total (r : Rule A Z) (defaultOutput : Z) (h : History A) : J ⊕ Z :=
  (r h).getD (.inr defaultOutput)

/-- §20.4. Totalization preserves exactly the runs on every real input.
A correct rule on a nonempty input type already provides a possible default. -/
theorem Correct.runs_total_iff (hc : Correct q valid r) (d : Z) :
    Runs q (some ∘ total r d) x [] js z ↔ Runs q r x [] js z := by
  have keep : ∀ a b, r a = some b → (some ∘ total r d) a = some b := by
    intro a b e
    simp only [Function.comp_apply, total, e, Option.getD_some]
  refine ⟨fun e => ?_, fun e => e.extend keep⟩
  obtain ⟨ks, t, e', _⟩ := hc x
  obtain ⟨rfl, rfl⟩ := e.unique (e'.extend keep)
  exact e'

/-- §20.4. A real input suffices to obtain a total rule with identical
behavior, with no assumption on the output type. -/
theorem Correct.exists_total (hc : Correct q valid r) (input : U) :
    ∃ f : History A → J ⊕ Z, ∀ x js z, Runs q (some ∘ f) x [] js z ↔ Runs q r x [] js z := by
  obtain ⟨_, d, _, _⟩ := hc input
  exact ⟨total r d, fun _ _ _ => hc.runs_total_iff d⟩

/-- §20.4. Execute against an answer oracle with a budget counting queries.
Even with budget zero a final instruction can still be returned. -/
def execute (r : Rule A Z) (answer : ∀ j, A j) (h : History A) (budget : ℕ) : Option Z :=
  match r h with
  | none => none
  | some (.inr z) => some z
  | some (.inl j) =>
    match budget with
    | 0 => none
    | n + 1 => execute r answer (⟨j, answer j⟩ :: h) n

/-- API for executing a known finite run with any adequate budget. -/
theorem Runs.execute_eq (e : Runs q r x h js z) {n : ℕ} (hn : js.length ≤ n) :
    execute r (fun j => q j x) h n = some z := by
  induction e generalizing n with
  | stop d => rw [execute, d]
  | ask d _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ n =>
      rw [execute, d]
      exact ih (Nat.le_of_succ_le_succ hn)

/-- The budgeted evaluator returns an output exactly when there is a
terminating run of the prescribed cost or less. -/
theorem execute_eq_some_iff {n : ℕ} :
    execute r (fun j => q j x) h n = some z ↔
      ∃ js, Runs q r x h js z ∧ js.length ≤ n := by
  refine ⟨?_, fun ⟨_, e, hn⟩ => e.execute_eq hn⟩
  induction n generalizing h with
  | zero =>
    rw [execute]
    cases d : r h with
    | none => simp
    | some a =>
      cases a with
      | inl j => simp
      | inr t =>
        intro e
        cases Option.some.inj e
        exact ⟨[], .stop d, Nat.le_refl _⟩
  | succ n ih =>
    rw [execute]
    cases d : r h with
    | none => simp
    | some a =>
      cases a with
      | inl j =>
        intro e
        obtain ⟨js, es, hn⟩ := ih e
        exact ⟨j :: js, .ask d es, Nat.succ_le_succ hn⟩
      | inr t =>
        intro e
        cases Option.some.inj e
        exact ⟨[], .stop d, Nat.zero_le _⟩

end SHIGURE.Query.Decision
