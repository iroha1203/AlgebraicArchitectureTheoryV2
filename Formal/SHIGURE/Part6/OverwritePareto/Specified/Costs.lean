import Formal.SHIGURE.Part6.OverwritePareto.Specified.Answers
import Formal.SHIGURE.Part6.RepairObservation.Linear.Optimal
import Formal.SHIGURE.Part6.RepairObservation.Linear.Static

/-! # Prices and optimal rules for designated sets of edges

## Implementation notes

Apply Theorems 21.6, 21.21 and 21.23 to (21.20), with the actual
substitution supplying the reference run. Repeated questions count on
every run. Comparing infima needs no finiteness assumption on the menu.
For attainment of the weighted optimum we use the finite menu of
Proposition 21.30 and keep the list of questions and the physical
meaning of the final reply.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open scoped NNReal ENNReal
variable (N : Submodule R P) (v₀ : P)
  (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val)
variable {J : Type*} {Y : J → Type*} [∀ j, AddCommGroup (Y j)] [∀ j, Module R (Y j)]
  (q : ∀ j, P →ₗ[R] Y j) (c : J → ℝ≥0)

local notation "Q" => (ask (fun v => v - v₀ ∈ N) q)

include sol

/-- Theorem 21.28 with (21.7). The feasible sets for both count
problems are determined by the effective operator of the written set. -/
theorem overwrite_counts :
    staticCount Q (fun x => (D.overwriteSystem K).Valid x.val) =
        minCount (covers q N (D.overwriteB K)) ∧
      adaptiveCount Q (fun x => (D.overwriteSystem K).Valid x.val) =
        minCount (covers q N (D.overwriteB K)) := by
  obtain ⟨_, hx⟩ := D.overwrite_solvable_of_laws K sol
  have e := (D.overwriteSystem K).numerical_count q (translate N v₀) hx
  exact ⟨((D.overwriteSystem K).numerical_staticCount q (translate N v₀)).trans e, e⟩

/-- Proposition 21.30. The price of an optimal static or adaptive
overwrite uses exactly the finite sets satisfying (21.21). -/
theorem overwrite_costs :
    staticCost Q (fun x => (D.overwriteSystem K).Valid x.val) c =
        minCost c (covers q N (D.overwriteB K)) ∧
      adaptiveCost Q (fun x => (D.overwriteSystem K).Valid x.val) c =
        minCost c (covers q N (D.overwriteB K)) := by
  obtain ⟨_, hx⟩ := D.overwrite_solvable_of_laws K sol
  have e := (D.overwriteSystem K).numerical_cost q c (translate N v₀) hx
  exact ⟨((D.overwriteSystem K).numerical_staticCost q c (translate N v₀)).trans e, e⟩

/-- The infinite value means no history-dependent rule can terminate
correctly, even when the menu contains arbitrarily cheap questions. -/
theorem overwrite_infinite_iff :
    adaptiveCost Q (fun x => (D.overwriteSystem K).Valid x.val) c = ∞ ↔
      ¬ ∃ r, Correct Q (fun x => (D.overwriteSystem K).Valid x.val) r := by
  obtain ⟨_, hx⟩ := D.overwrite_solvable_of_laws K sol
  rw [(D.overwrite_costs K N v₀ sol q c).2, minCost_eq_top_iff]
  exact ((D.overwriteSystem K).numerical_procedure q (translate N v₀) hx).not.symm

/-- Proposition 21.30. With finite prices on a finite menu, whenever
a correct rule exists there is an optimal fixed schedule. Each returned
array realizes actual operations and every failure excludes them all. -/
theorem overwrite_optimal [Finite J]
    (feasible : ∃ r, Correct Q (fun x => (D.overwriteSystem K).Valid x.val) r) :
    ∃ S : Finset J, setCost c S = staticCost Q (fun x => (D.overwriteSystem K).Valid x.val) c ∧
      Selects (observe Q S) (fun x => (D.overwriteSystem K).Valid x.val) ∧
      ∃ r, Correct Q (fun x => (D.overwriteSystem K).Valid x.val) r ∧
        worstCost Q r c = adaptiveCost Q (fun x => (D.overwriteSystem K).Valid x.val) c ∧
        ∀ x, ∃ z, Runs Q r x [] S.toList z ∧
          match z with
          | none => ¬ ∃ g, D.IsReplacement K x.val g
          | some a => D.IsReplacement K x.val (D.overwrite K a x.val) := by
  obtain ⟨x, a, ha⟩ := sol
  have align := D.alignment_of_laws K a x.val ha
  have hx := (D.overwrite_solvable_iff K align x.val).mpr ⟨a, ha⟩
  have sets := ((D.overwriteSystem K).numerical_procedure q (translate N v₀) hx).mp feasible
  obtain ⟨S, hS, price, r, ok, runs, opt⟩ :=
    (D.overwriteSystem K).numerical_optimal q c (translate N v₀) hx sets
  refine ⟨S, price.trans (D.overwrite_costs K N v₀ ⟨x, a, ha⟩ q c).1.symm,
    (D.overwrite_selects_iff K N v₀ ⟨x, a, ha⟩ q S).mpr hS, r, ok, opt, ?_⟩
  intro y
  obtain ⟨z, e, hz⟩ := runs y
  exact ⟨z, e, (D.overwrite_valid_physical K align y.val z).mp hz⟩

end SHIGURE.Ariadne.Network.Primitives
