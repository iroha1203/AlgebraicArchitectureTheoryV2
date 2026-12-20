import Mathlib.Data.Set.Basic

/-! # Permitted replacement sets and concrete values

## Implementation notes

Definition 21.31 uses inclusion of sets of edges. A preorder permits
both ordinary subsets and the finite subsets supplied as table data.
The coefficient type depends on the actual replaced set. Placing this
set in the output, independently of the permitted scope, allows reuse
of exactly the same answer when that scope grows. The relation on a
concrete pair evaluates the primitive laws and fixed conditions after
substitution.
-/

namespace SHIGURE.Overwrite.Choice

universe u e v
variable {U : Type u} {E : Type e} [Preorder E] {V : E → Type v}

/-- Definition 21.31. Either a particular set and its explicit coefficients
or the assertion that every permitted replacement is impossible. -/
abbrev Output (V : E → Type v) := Option (Sigma V)

/-- Definition 21.31. The inputs admitting some permitted concrete repair. -/
def solv (law : ∀ k, U → V k → Prop) (s : E) : Set U :=
  {x | ∃ k, k ≤ s ∧ ∃ a, law k x a}

/-- Definition 21.31. The scope restricts the replaced set. Only the
absence of every valid replacement licenses the failure answer. -/
def valid (law : ∀ k, U → V k → Prop) (s : E) (x : U) : Output V → Prop
  | some ⟨k, a⟩ => k ≤ s ∧ law k x a
  | none => x ∉ solv law s

variable {law : ∀ k, U → V k → Prop} {s k : E} {x : U} {a : V k}

/-- The actual overwritten set and fixed coefficients witness solvability. -/
theorem mem_solv : x ∈ solv law s ↔ ∃ k, k ≤ s ∧ ∃ a, law k x a := Iff.rfl

/-- Definition 21.31. Membership in a permitted scope and the law after
substitution are the two tests on a concrete answer. -/
theorem valid_some : valid law s x (some ⟨k, a⟩) ↔ k ≤ s ∧ law k x a := Iff.rfl

/-- Definition 21.31. A valid failure answer excludes every concrete repair. -/
theorem valid_none : valid law s x none ↔ x ∉ solv law s := Iff.rfl

/-- Definition 21.31. Real solvability and validity of some concrete answer coincide. -/
theorem solv_iff_some : x ∈ solv law s ↔ ∃ r, valid law s x (some r) := by
  constructor
  · rintro ⟨k, h, a, e⟩
    exact ⟨⟨k, a⟩, valid_some.mpr ⟨h, e⟩⟩
  · rintro ⟨⟨k, a⟩, e⟩
    exact ⟨k, (valid_some.mp e).1, a, (valid_some.mp e).2⟩

/-- Each individual input has an answer, even if a shared answer on
an observation fiber is impossible. -/
theorem exists_valid (law : ∀ k, U → V k → Prop) (s : E) (x : U) :
    ∃ z, valid law s x z := by
  by_cases h : x ∈ solv law s
  · obtain ⟨r, hr⟩ := solv_iff_some.mp h
    exact ⟨some r, hr⟩
  · exact ⟨none, valid_none.mpr h⟩

/-- Definition 21.31. On an entire family, either every row is impossible
or a single pair must satisfy all rows with the same coefficient values. -/
theorem common_iff (law : ∀ k, U → V k → Prop) (s : E) (inputs : Set U) :
    (∃ z, ∀ x ∈ inputs, valid law s x z) ↔
      (∀ x ∈ inputs, x ∉ solv law s) ∨ (∃ k, k ≤ s ∧ ∃ a, ∀ x ∈ inputs, law k x a) := by
  constructor
  · rintro ⟨_ | ⟨k, a⟩, h⟩
    · exact .inl h
    · rcases inputs.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact .inl (fun _ hy => (Set.notMem_empty _ (he ▸ hy)).elim)
      · exact .inr ⟨k, (valid_some.mp (h x hx)).1, a,
          fun y hy => (valid_some.mp (h y hy)).2⟩
  · rintro (h | ⟨k, hk, a, h⟩)
    · exact ⟨none, h⟩
    · exact ⟨some ⟨k, a⟩, fun x hx => valid_some.mpr ⟨hk, h x hx⟩⟩

end SHIGURE.Overwrite.Choice
