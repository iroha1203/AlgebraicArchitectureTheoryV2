import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Finite tables of all valid outputs

## Implementation notes

The direct enumeration method in §21.5 works for a general relation
on inputs and outputs. The supplied finite lists can contain duplicates.
Filtering the output list by the tests on every candidate in a fiber
computes the intersection of all valid answer sets, including its
empty case. No ordering or equality decision on the outputs is needed.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]

/-- Proposition 21.9(5). All listed valid outputs on one input. -/
def outputs (zs : List Z) (x : U) : List Z :=
  zs.filter fun z => decide (valid x z)

/-- API for the directly computed output list. -/
theorem mem_outputs {zs : List Z} (all : ∀ z, z ∈ zs) {x : U} {z : Z} :
    z ∈ outputs valid zs x ↔ valid x z := by
  rw [outputs, List.mem_filter, and_iff_right (all z), decide_eq_true_eq]

/-- Proposition 21.9(5). Compute a whole list of shared valid outputs. -/
def shared (zs : List Z) (xs : List U) : List Z :=
  zs.filter fun z => decide (∀ x ∈ xs, valid x z)

/-- The test for a shared answer is exactly simultaneous validity. -/
theorem mem_shared {zs : List Z} (all : ∀ z, z ∈ zs) {xs : List U} {z : Z} :
    z ∈ shared valid zs xs ↔ ∀ x ∈ xs, valid x z := by
  rw [shared, List.mem_filter, and_iff_right (all z), decide_eq_true_eq]

/-- Proposition 21.9(5). The filtered list represents the intersection
of all the output lists of the rows in the observation fiber. -/
theorem shared_iff_intersection {zs : List Z} (all : ∀ z, z ∈ zs) {xs : List U} {z : Z} :
    z ∈ shared valid zs xs ↔ ∀ x ∈ xs, z ∈ outputs valid zs x := by
  simp only [mem_shared valid all, mem_outputs valid all]

/-- API detecting a fiber on which no answer is possible. -/
theorem shared_empty_iff {zs : List Z} (all : ∀ z, z ∈ zs) {xs : List U} :
    shared valid zs xs = [] ↔ ¬ ∃ z, ∀ x ∈ xs, valid x z := by
  rw [List.eq_nil_iff_forall_not_mem, not_exists]
  simp only [mem_shared valid all]

variable [∀ j, DecidableEq (A j)]

/-- Proposition 21.9(5). Group the input table by selected answer coordinates. -/
def fiber (q : ∀ j, U → A j) (us : List U) (t : Finset J) (x : U) : List U :=
  us.filter fun y => decide (∀ j ∈ t, q j x = q j y)

/-- The computed group of rows is exactly the observation fiber. -/
theorem mem_fiber {q : ∀ j, U → A j} {us : List U} (rows : ∀ x, x ∈ us)
    {t : Finset J} {x y : U} :
    y ∈ fiber q us t x ↔ observe q (t : Set J) x = observe q t y := by
  rw [fiber, List.mem_filter, and_iff_right (rows y), decide_eq_true_eq, observe_eq_iff]
  rfl

/-- API spelling out the output test in terms of actual observation equality. -/
theorem shared_fiber_empty_iff {q : ∀ j, U → A j} {us : List U} {zs : List Z}
    (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs) {t : Finset J} {x : U} :
    shared valid zs (fiber q us t x) = [] ↔
      ¬ ∃ z, ∀ y, observe q (t : Set J) x = observe q t y → valid y z := by
  simp only [shared_empty_iff valid all, mem_fiber rows]

end SHIGURE.Query.Enumeration
