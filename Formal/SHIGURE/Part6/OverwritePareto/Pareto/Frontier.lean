import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Minimum
import Mathlib.Order.Minimal

/-! # Pareto minimality and reduction to scope minima

## Implementation notes

Theorem 21.34 compares pairs by the product order. We use mathlib's
`Minimal` and its criterion for restricting a predicate to a family
which contains a lower bound for each original element. The computable
filter acts on witnesses, so each surviving cost pair still has an
executable decoder attached to it.
-/

namespace SHIGURE.Overwrite.Pareto

open scoped NNRat

universe u i w e z r
variable {U : Type u} {J : Type i} {A : J → Type w} {S : Type e} {Z : S → Type z}

/-- Theorem 21.34. Product strict inequality means weak improvement
in both costs and strict improvement in at least one of them. -/
theorem price_lt_iff {x y : Price} :
    x < y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ (x.1 < y.1 ∨ x.2 < y.2) := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨h, ne⟩
    refine ⟨h.1, h.2, or_iff_not_imp_left.mpr ?_⟩
    intro n
    exact lt_of_not_ge (fun h₂ => ne ⟨le_of_not_gt n, h₂⟩)
  · rintro ⟨h₁, h₂, h⟩
    exact ⟨⟨h₁, h₂⟩, fun k => h.elim (fun e => e.not_ge k.1) (fun e => e.not_ge k.2)⟩

/-- Theorem 21.34. Standard minimality is the absence of an improving
sufficient pair with the indicated coordinate inequalities. -/
theorem minimal_price_iff {B : Set Price} {x : Price} :
    Minimal (· ∈ B) x ↔ x ∈ B ∧
      ¬ ∃ y ∈ B, y.1 ≤ x.1 ∧ y.2 ≤ x.2 ∧ (y.1 < x.1 ∨ y.2 < x.2) := by
  rw [minimal_iff_forall_lt]
  exact and_congr_right fun _ =>
    ⟨fun h ⟨_, hy, lt⟩ => h (price_lt_iff.mpr lt) hy,
      fun h _ lt hy => h ⟨_, hy, price_lt_iff.mp lt⟩⟩

/-- Theorem 21.34. The Pareto frontier consists exactly of the
nondominated pairs of scope cost and finite minimum observation cost. -/
theorem minimal_iff_reduced [Finite J] (q : ∀ j, U → A j)
    (valid : ∀ s, U → Z s → Prop) (w : S → ℚ≥0) (c : J → ℚ≥0) (x : Price) :
    Minimal (· ∈ attainable q valid w c) x ↔ Minimal (· ∈ reduced q valid w c) x :=
  minimal_iff_minimal_of_imp_of_forall (fun _ h => reduced_subset h)
    (fun _ h => exists_reduced_le h)

/-- Theorem 21.34. Test strict improvement by the four rational comparisons. -/
def improves (x y : Price) : Bool :=
  decide (x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ (x.1 < y.1 ∨ x.2 < y.2))

/-- API relating the finite test to strict product order. -/
theorem improves_iff {x y : Price} : improves x y = true ↔ x < y := by
  rw [improves, decide_eq_true_eq, price_lt_iff]

variable {D : Type r}

/-- Theorem 21.34. Retain every witness whose price is not improved by
any witness in the supplied finite family. -/
def frontier (price : D → Price) (xs : List D) : List D :=
  xs.filter fun x => xs.all fun y => !(improves (price y) (price x))

/-- API for filtering enumerated witnesses without comparing the
decoders themselves for equality. -/
theorem mem_frontier {price : D → Price} {xs : List D} {x : D} :
    x ∈ frontier price xs ↔ x ∈ xs ∧ ∀ y ∈ xs, ¬ price y < price x := by
  simp only [frontier, List.mem_filter, List.all_eq_true, Bool.not_eq_true',
    improves, decide_eq_false_iff_not, price_lt_iff]

/-- Theorem 21.34. If a finite list presents a price set, the filtered
witnesses present exactly its minimal elements. -/
theorem mem_frontier_iff {price : D → Price} {xs : List D} {B : Set Price}
    (enumerated : ∀ y, (∃ d ∈ xs, price d = y) ↔ y ∈ B) {x : D} :
    x ∈ frontier price xs ↔ x ∈ xs ∧ Minimal (· ∈ B) (price x) := by
  rw [mem_frontier, minimal_iff_forall_lt]
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, (enumerated _).mp ⟨x, hx, rfl⟩, ?_⟩
    intro y lt hy
    obtain ⟨d, hd, rfl⟩ := (enumerated y).mpr hy
    exact hn d hd lt
  · rintro ⟨hx, _, h⟩
    exact ⟨hx, fun d hd lt => h lt ((enumerated _).mp ⟨d, hd, rfl⟩)⟩

end SHIGURE.Overwrite.Pareto
