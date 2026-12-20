import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Table

/-! # Testing one query set by direct enumeration

## Implementation notes

Proposition 21.9(5) groups inputs by exact replies. Checking a fiber
once for each of its members avoids choosing an ordering of the
response alphabet. The first bad row gives a concrete obstruction.
When the required outputs are single values, the test reduces to
constancy of that value on each observation fiber.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [∀ j, DecidableEq (A j)]

/-- Proposition 21.9(5). Find a row whose observation fiber has no
common output. -/
def failure (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (us : List U) (zs : List Z) (t : Finset J) : Option U :=
  us.find? fun x => (shared valid zs (fiber q us t x)).isEmpty

variable {q : ∀ j, U → A j} {valid : U → Z → Prop} [∀ x, DecidablePred (valid x)]
variable {us : List U} {zs : List Z} {t : Finset J} {x : U}

/-- The returned row really has no common output. -/
theorem failure_some (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (e : failure q valid us zs t = some x) :
    ¬ ∃ z, ∀ y, observe q (t : Set J) x = observe q t y → valid y z := by
  rw [failure] at e
  have bad := List.find?_some e
  exact (shared_fiber_empty_iff valid rows all).mp (List.isEmpty_iff.mp bad)

/-- Proposition 21.9(5). The test passes exactly the sufficient observations. -/
theorem failure_none_iff (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs) :
    failure q valid us zs t = none ↔ Selects (observe q (t : Set J)) valid := by
  rw [failure, List.find?_eq_none, selects_iff_common]
  simp only [List.isEmpty_iff, shared_fiber_empty_iff valid rows all, not_not]
  exact ⟨fun h x => h x (rows x), fun h x _ => h x⟩

/-- A functional output such as the feasibility bit needs exactly the
fiberwise constancy test of Theorem 20.4. -/
theorem failure_none_iff_sufficient [DecidableEq Z] (p : U → Z)
    (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs) :
    failure q (fun x z => p x = z) us zs t = none ↔
      Sufficient (observe q (t : Set J)) p := by
  rw [failure_none_iff rows all, selects_eq_iff]

/-- A failure also gives a direct refutation of static sufficiency. -/
theorem not_selects (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (e : failure q valid us zs t = some x) :
    ¬ Selects (observe q (t : Set J)) valid :=
  fun h => failure_some rows all e ((selects_iff_common _ _).mp h x)

end SHIGURE.Query.Enumeration
