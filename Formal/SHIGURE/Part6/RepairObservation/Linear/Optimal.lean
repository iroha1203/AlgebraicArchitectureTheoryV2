import Formal.SHIGURE.Part6.RepairObservation.Linear.Weighted

/-! # Attaining the weighted affine optima

Theorems 21.21 and 21.23. On a finite menu, a cheapest sufficient
schedule gives an actual correct history rule when a solution exists.
In the entirely insoluble case the very first instruction returns failure.

## Implementation notes

The run specification keeps the order of the selected questions and
uses each index once. The price of this list is the worst cost as soon
as there is an input. The case with no soluble point, including the
empty fiber, uses zero cost directly and needs no such assumption.
-/

namespace SHIGURE

open Query Query.Decision
open scoped NNReal ENNReal

/-- API for the upper bound in Theorem 21.21. A decoder on the actual
image yields a procedure which pays exactly the chosen set's price
on the nonempty input type, independently of the replies received. -/
theorem Query.Decision.exists_rule_cost_of_selects {J U Z : Type*} {A : J → Type*}
    {q : ∀ j, U → A j} {valid : U → Z → Prop} (c : J → ℝ≥0) (x : U) {s : Finset J}
    (hs : Selects (observe q (s : Set J)) valid) :
    ∃ r, Correct q valid r ∧ (∀ y, ∃ z, Runs q r y [] s.toList z ∧ valid y z) ∧
      worstCost q r c = setCost c s := by
  obtain ⟨r, h⟩ := exists_rule_of_selects hs
  refine ⟨r, ?_, h, le_antisymm (worstCost_le_iff.mpr ?_) ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := h y
    exact ⟨_, z, hz⟩
  · intro y js z e
    obtain ⟨_, e', _⟩ := h y
    rw [(e.unique e').1, runCost_toList]
  · obtain ⟨_, e, _⟩ := h x
    rw [← runCost_toList]
    exact e.runCost_le_worstCost c

namespace Correction

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)
variable {J : Type*} {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
  {F : Set V} {N : Submodule R V} (q : ∀ j, V →ₗ[R] A j) (c : J → ℝ≥0)
  (shape : ∀ x : F, ∀ v : V, v ∈ F ↔ v - x.val ∈ N)
  {x : F} (sol : E.Solvable x.val)

include shape sol in
/-- Theorem 21.21. If the finite menu has a sufficient decision set,
a minimizing one is read in full on each input by an optimal rule. -/
theorem decision_optimal [Finite J] (h : ∃ s, covers q N E.direction s) :
    ∃ s, covers q N E.direction s ∧ setCost c s = minCost c (covers q N E.direction) ∧
      ∃ r, Correct (ask F q) (fun v => E.Decision v.val) r ∧
        (∀ y, ∃ z, Runs (ask F q) r y [] s.toList z ∧ E.Decision y.val z) ∧
        worstCost (ask F q) r c = adaptiveCost (ask F q) (fun v => E.Decision v.val) c := by
  obtain ⟨s, hs, e⟩ := exists_minCost c h
  refine ⟨s, hs, e, ?_⟩
  rw [E.decision_cost q c shape sol, ← e]
  exact exists_rule_cost_of_selects c x ((E.decides_iff q shape sol s).mpr hs)

include shape sol in
/-- Theorem 21.21. The numerical upper bound realizes the minimum
while returning one concrete correction or failure on every run. -/
theorem numerical_optimal [Finite J] (h : ∃ s, covers q N E.B s) :
    ∃ s, covers q N E.B s ∧ setCost c s = minCost c (covers q N E.B) ∧
      ∃ r, Correct (ask F q) (fun v => E.Valid v.val) r ∧
        (∀ y, ∃ z, Runs (ask F q) r y [] s.toList z ∧ E.Valid y.val z) ∧
        worstCost (ask F q) r c = adaptiveCost (ask F q) (fun v => E.Valid v.val) c := by
  obtain ⟨s, hs, e⟩ := exists_minCost c h
  refine ⟨s, hs, e, ?_⟩
  rw [E.numerical_cost q c shape sol, ← e]
  exact exists_rule_cost_of_selects c x ((E.corrects_iff q shape sol s).mpr hs)

omit [∀ j, AddCommGroup (A j)] in
/-- The cost of a rule returning a common answer immediately, including
on an empty fiber, is zero. -/
private theorem stop_cost {U Z : Type*} (o : ∀ j : J, U → A j) {valid : U → Z → Prop}
    (z : Z) (hz : ∀ x, valid x z) :
    Correct o valid (fun _ => some (.inr z)) ∧
      worstCost o (fun _ => some (.inr z)) c = 0 := by
  refine ⟨fun x => ⟨[], z, .stop rfl, hz x⟩, bot_unique (worstCost_le_iff.mpr ?_)⟩
  intro x js t e
  rw [(e.unique (Runs.stop (z := z) rfl)).1, runCost_nil]
  exact le_rfl

/-- Theorems 21.21 and 21.23. Entirely insoluble input admits explicit
zero-cost procedures for both output types regardless of the menu. -/
theorem impossible_rules (bad : ∀ x : F, ¬ E.Solvable x.val) :
    (Correct (ask F q) (fun v => E.Decision v.val) (fun _ => some (.inr false)) ∧
      worstCost (ask F q) (fun _ => some (.inr false)) c = 0) ∧
    (Correct (ask F q) (fun v => E.Valid v.val) (fun _ => some (.inr none)) ∧
      worstCost (ask F q) (fun _ => some (.inr (none : Option H))) c = 0) :=
  ⟨stop_cost c _ false (fun x => (E.decide_false _).mpr (bad x)),
    stop_cost c _ none (fun x => bad x)⟩

end Correction
end SHIGURE
