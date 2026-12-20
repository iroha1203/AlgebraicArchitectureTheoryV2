import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # Weighted observation of an affine correction equation

Theorem 21.21. For both output relations, the same kernel inclusion
controls a single execution through a soluble point and the existence
of a decoder on the entire observation image.

## Implementation notes

The reference-input argument uses the ordered list of queries of an
arbitrary terminating procedure. Nonnegativity allows removal of repeats
in the lower bound. The upper bound reads each selected index once.
No finiteness of the input module, the output modules or the answer
groups is needed. For arbitrary menus we get equality of infima over
finite sets. Finiteness of the menu is used for attainment.
-/

namespace SHIGURE.Correction

open Query Query.Decision
open scoped NNReal ENNReal

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)
variable {J : Type*} {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
  {F : Set V} {N : Submodule R V} (q : ∀ j, V →ₗ[R] A j) (c : J → ℝ≥0)
  (shape : ∀ x : F, ∀ v : V, v ∈ F ↔ v - x.val ∈ N)
  {x : F} (sol : E.Solvable x.val)

include shape sol in
/-- Theorem 21.21 for a Boolean decision. At the soluble point the
output forces every unobserved direction into the correction image. -/
theorem decision_cost :
    adaptiveCost (ask F q) (fun v => E.Decision v.val) c =
      minCost c (covers q N E.direction) :=
  adaptiveCost_eq_minCost _ _ c x _
    (fun s => E.decision_lower shape (measurement q s) sol)
    (fun s => E.decision_upper shape (measurement q s))

include shape sol in
/-- Theorem 21.21 for a fully evaluated correction. The particular
vector returned at the soluble point forces equality of right hand sides. -/
theorem numerical_cost :
    adaptiveCost (ask F q) (fun v => E.Valid v.val) c = minCost c (covers q N E.B) :=
  adaptiveCost_eq_minCost _ _ c x _
    (fun s => E.numerical_lower shape (measurement q s) sol)
    (fun s => E.numerical_upper shape (measurement q s))

/-- Theorems 21.21 and 21.23. If no input has a solution, the two
procedures returning false and the failure symbol incur no charge. -/
theorem impossible_costs (bad : ∀ x : F, ¬ E.Solvable x.val) :
    adaptiveCost (ask F q) (fun v => E.Decision v.val) c = 0 ∧
    adaptiveCost (ask F q) (fun v => E.Valid v.val) c = 0 :=
  ⟨adaptiveCost_zero _ c false (fun x => (E.decide_false _).mpr (bad x)),
    adaptiveCost_zero _ c none (fun x => bad x)⟩

omit [∀ j, AddCommGroup (A j)] in
/-- The empty schedule attains the static optimum for a common reply.
This applies also to an empty known-information fiber. -/
private theorem static_zero {U Z : Type*} (o : ∀ j : J, U → A j) {valid : U → Z → Prop}
    (z : Z) (ok : ∀ x, valid x z) : staticCost o valid c = 0 := by
  have h : Selects (observe o (∅ : Finset J)) valid := ⟨fun _ => z, ok⟩
  apply bot_unique
  have b := minCost_le (P := fun s : Finset J => Selects (observe o s) valid) c (s := ∅) h
  rw [setCost_eq_coe, Finset.sum_empty, ENNReal.coe_zero] at b
  exact b

include shape in
/-- Theorem 21.21. The static and adaptive decision costs agree also
when the test has constant negative answer or no decoder exists. -/
theorem decision_staticCost :
    staticCost (ask F q) (fun v => E.Decision v.val) c =
      adaptiveCost (ask F q) (fun v => E.Decision v.val) c := by
  by_cases h : ∃ x : F, E.Solvable x.val
  · obtain ⟨x, hx⟩ := h
    rw [E.decision_cost q c shape hx]
    exact staticCost_eq_minCost _ _ c _ fun s => E.decides_iff q shape hx s
  · have bad := not_exists.mp h
    rw [(E.impossible_costs q c bad).1]
    exact static_zero c _ false fun x => (E.decide_false _).mpr (bad x)

include shape in
/-- Theorem 21.21. The same cost equality holds with multiple possible
numerical outputs for a single input. -/
theorem numerical_staticCost :
    staticCost (ask F q) (fun v => E.Valid v.val) c =
      adaptiveCost (ask F q) (fun v => E.Valid v.val) c := by
  by_cases h : ∃ x : F, E.Solvable x.val
  · obtain ⟨x, hx⟩ := h
    rw [E.numerical_cost q c shape hx]
    exact staticCost_eq_minCost _ _ c _ fun s => E.corrects_iff q shape hx s
  · have bad := not_exists.mp h
    rw [(E.impossible_costs q c bad).2]
    exact static_zero c _ none fun x => bad x

include shape sol in
/-- Theorem 21.21. An empty family of sufficient decision sets is
equivalent both to infinite cost and to absence of correct procedures. -/
theorem decision_cost_top :
    adaptiveCost (ask F q) (fun v => E.Decision v.val) c = ∞ ↔
      ¬ ∃ r, Correct (ask F q) (fun v => E.Decision v.val) r := by
  rw [E.decision_cost q c shape sol, minCost_eq_top_iff, E.decision_procedure q shape sol]

include shape sol in
/-- Theorem 21.21. The infinite-cost criterion for numerical procedures
uses the kernel of the input matrix before passing to the quotient. -/
theorem numerical_cost_top :
    adaptiveCost (ask F q) (fun v => E.Valid v.val) c = ∞ ↔
      ¬ ∃ r, Correct (ask F q) (fun v => E.Valid v.val) r := by
  rw [E.numerical_cost q c shape sol, minCost_eq_top_iff, E.numerical_procedure q shape sol]

end SHIGURE.Correction
