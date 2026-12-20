import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Rational
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Separators

/-! # Decision and construction from finite tables

## Implementation notes

Theorem 21.20 uses the same explicit input rows and query columns for
both prices. The negative result contains an indistinguishable pair of
actual rows. The positive result includes a minimum static schedule,
its rational price, the adaptive score and the tree. The score is stored
in the arithmetic type of the search, and proved finite on success.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNRat NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq U] [DecidableEq J] [DecidableEq Z] [∀ j, DecidableEq (A j)]

/-- Theorem 21.20. Produce an obstruction or both optima with their
witnesses. The fallback schedule cannot occur on complete input tables. -/
def solve (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℚ≥0)
    (us : List U) (js : List J) (s : Finset U) :
    (U × U) ⊕ (List J × ℚ≥0 × WithTop ℚ≥0 × Tree A Z) :=
  match collision q p us js s with
  | some pair => .inl pair
  | none =>
    let ks := (staticPlan q p c js s).getD js
    let a := optimize q p c us js s
    .inr (ks, rationalCost c ks.toFinset, a.1, a.2)

variable {q : ∀ j : J, U → A j} {p : U → Z} {c : J → ℚ≥0} {s : Finset U}
variable {us : List U} {js ks : List J}

/-- API for identifying the negative branch with the collision scan. -/
theorem solve_inl_iff {pair : U × U} :
    solve q p c us js s = .inl pair ↔ collision q p us js s = some pair := by
  rw [solve]
  cases collision q p us js s <;> simp

/-- Theorem 21.20. Each reported obstruction has two different outputs,
no separating question, and excludes both static and adaptive solutions. -/
theorem solve_negative (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js) {x y : U}
    (e : solve q p c us js s = .inl (x, y)) :
    x ∈ s ∧ y ∈ s ∧ p x ≠ p y ∧ (∀ j, q j x = q j y) ∧
      staticValue q p (realWeight ∘ c) s = ∞ ∧ value q p (realWeight ∘ c) s = ∞ ∧
      ¬ ∃ r, Correct (restricted q s) (goal p s) r := by
  have h := solve_inl_iff.mp e
  obtain ⟨hx, hy, ne, eq⟩ := collision_some cols h
  exact ⟨hx, hy, ne, eq, (collision_iff_static_top _ rows cols).mp ⟨x, y, h⟩,
    (collision_iff_value_top _ rows cols).mp ⟨x, y, h⟩, no_correct_of_empty_edge hx hy ne eq⟩

/-- §21.10. Every impossible instance is detected by this same algorithm. -/
theorem solve_failure_iff (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js) :
    (∃ x y, solve q p c us js s = .inl (x, y)) ↔
      ¬ ∃ r, Correct (restricted q s) (goal p s) r := by
  simp only [solve_inl_iff]
  exact (collision_iff_value_top (realWeight ∘ c) rows cols).trans (value_eq_top_iff _)

/-- API ensuring the effective static search succeeds whenever the pair
scan has found no obstruction. -/
theorem staticPlan_of_no_collision (c : J → ℚ≥0)
    (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js) (h : collision q p us js s = none) :
    ∃ ks, staticPlan q p c js s = some ks := by
  cases e : staticPlan q p c js s with
  | some ks => exact ⟨ks, rfl⟩
  | none =>
    have lt := staticValue_lt_top_of_hits (realWeight ∘ c) (hits_of_no_collision rows h)
    exact (lt.ne ((staticPlan_none_iff cols).mp e)).elim

/-- Theorem 21.20. The positive branch realizes the minimum over all
static choices and the optimum over arbitrary adaptive history rules,
with a finite execution budget for the returned tree. -/
theorem solve_positive (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js)
    {a : ℚ≥0} {b : WithTop ℚ≥0} {tree : Tree A Z}
    (e : solve q p c us js s = .inr (ks, a, b, tree)) :
    ks.Nodup ∧ Hits q p s ks.toFinset ∧ a = rationalCost c ks.toFinset ∧
      interpret realWeight (a : WithTop ℚ≥0) = staticValue q p (realWeight ∘ c) s ∧
      b ≠ ⊤ ∧ interpret realWeight b = value q p (realWeight ∘ c) s ∧
      Correct (restricted q s) (goal p s) tree.compile ∧
      worstCost (restricted q s) tree.compile (realWeight ∘ c) = value q p (realWeight ∘ c) s ∧
      ∀ x ∈ s, execute tree.compile (fun j => q j x) [] s.card = some (p x) := by
  rw [solve] at e
  cases h : collision q p us js s with
  | some pair => rw [h] at e; cases e
  | none =>
    obtain ⟨l, hl⟩ := staticPlan_of_no_collision c rows cols h
    rw [h] at e
    simp only [hl, Option.getD_some, Sum.inr.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨hn, hh, cost⟩ := staticPlan_some cols hl
    have eq := optimize_value q p c rows cols
    have fin : (optimize q p c us js s).1 ≠ ⊤ := by
      rw [ne_eq, ← interpret_eq_top_iff (f := realWeight), eq]
      exact (lt_of_le_of_lt (value_le_staticValue _ _ _ _)
        (staticValue_lt_top_of_hits _ hh)).ne
    exact ⟨hn, hh, rfl, cost, fin, eq, optimize_spec rows cols fin⟩

end SHIGURE.Query.DecisionTree
