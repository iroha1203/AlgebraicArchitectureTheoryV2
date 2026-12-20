import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Static
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Restriction
import Mathlib.Data.List.ProdSigma

/-! # Certificates for an impossible observation problem

## Implementation notes

An empty separating edge is witnessed by two actual table rows.
Replaying one of their runs excludes every correct adaptive procedure,
even at zero query costs. Conversely, if the search reports no such
pair then reading the full list of columns suffices. This proof uses
only finite enumeration and equality tests for the effective part.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U}

/-- §21.10. Empty edges rule out correct procedures by deterministic replay. -/
theorem no_correct_of_empty_edge {x y : U} (hx : x ∈ s) (hy : y ∈ s)
    (ne : p x ≠ p y) (agree : ∀ j, q j x = q j y) :
    ¬ ∃ r, Correct (restricted q s) (goal p s) r :=
  no_correct_of_indistinguishable (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) agree
    (fun _ ex ey => ne (Eq.trans ex (Eq.symm ey)))

/-- API for bounding both optima by the cost of any finite hitting set. -/
theorem staticValue_lt_top_of_hits (c : J → ℝ≥0) {t : Finset J} (h : Hits q p s t) :
    staticValue q p c s < ∞ := by
  rw [staticValue_eq]
  refine lt_of_le_of_lt (minCost_le c h) ?_
  rw [setCost_eq_coe]
  exact ENNReal.coe_lt_top

variable [DecidableEq U] [DecidableEq Z] [∀ j, DecidableEq (A j)]

/-- Theorem 21.20. Find two rows with different required outputs but
identical replies to all listed questions. -/
def collision (q : ∀ j : J, U → A j) (p : U → Z) (us : List U) (js : List J)
    (s : Finset U) : Option (U × U) :=
  (us.product us).find? fun pair =>
    decide (pair.1 ∈ s ∧ pair.2 ∈ s ∧ p pair.1 ≠ p pair.2 ∧
      ∀ j ∈ js, q j pair.1 = q j pair.2)

variable {us : List U} {js : List J}

/-- §21.10. A returned pair gives an actual empty edge under column coverage. -/
theorem collision_some (cols : ∀ j, j ∈ js) {x y : U}
    (h : collision q p us js s = some (x, y)) :
    x ∈ s ∧ y ∈ s ∧ p x ≠ p y ∧ ∀ j, q j x = q j y := by
  rw [collision] at h
  have witness := List.find?_some h
  obtain ⟨hx, hy, ne, eq⟩ := of_decide_eq_true witness
  exact ⟨hx, hy, ne, fun j => eq j (cols j)⟩

/-- §21.10. Absence of a collision gives a concrete sufficient set,
namely all the listed columns. No column coverage is needed here. -/
theorem hits_of_no_collision [DecidableEq J] (rows : ∀ x ∈ s, x ∈ us)
    (h : collision q p us js s = none) : Hits q p s js.toFinset := by
  rw [collision, List.find?_eq_none] at h
  intro x hx y hy ne
  by_contra miss
  apply h (x, y) (List.mem_product.mpr ⟨rows x hx, rows y hy⟩)
  apply decide_eq_true
  refine ⟨hx, hy, ne, fun j hj => ?_⟩
  by_contra hne
  exact miss ⟨j, List.mem_toFinset.mpr hj, hne⟩

/-- Theorem 21.20. The scan detects precisely the infinite adaptive value. -/
theorem collision_iff_value_top (c : J → ℝ≥0) (rows : ∀ x ∈ s, x ∈ us)
    (cols : ∀ j, j ∈ js) :
    (∃ x y, collision q p us js s = some (x, y)) ↔ value q p c s = ∞ := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨hx, hy, ne, agree⟩ := collision_some cols h
    exact (value_eq_top_iff c).mpr (no_correct_of_empty_edge hx hy ne agree)
  · intro h
    cases e : collision q p us js s with
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
    | none =>
      classical
      have lt := staticValue_lt_top_of_hits c (hits_of_no_collision rows e)
      exact ((lt_of_le_of_lt (value_le_staticValue q p c s) lt).ne h).elim

/-- Theorem 21.20. The same pair also certifies precisely infinite static price. -/
theorem collision_iff_static_top (c : J → ℝ≥0) (rows : ∀ x ∈ s, x ∈ us)
    (cols : ∀ j, j ∈ js) :
    (∃ x y, collision q p us js s = some (x, y)) ↔ staticValue q p c s = ∞ := by
  constructor
  · intro h
    have hi := (collision_iff_value_top c rows cols).mp h
    exact top_unique (hi.ge.trans (value_le_staticValue q p c s))
  · intro h
    cases e : collision q p us js s with
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
    | none =>
      classical
      exact ((staticValue_lt_top_of_hits c (hits_of_no_collision rows e)).ne h).elim

end SHIGURE.Query.DecisionTree
