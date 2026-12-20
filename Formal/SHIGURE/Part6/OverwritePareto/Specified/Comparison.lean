import Formal.SHIGURE.Part6.OverwritePareto.Specified.Costs

/-! # Comparing two prescribed overwrite sets

## Implementation notes

Proposition 21.30 compares kernels on the same module of displacements.
The designations need not be nested. Their assignments have different
types and their soluble points may be different. We compare admissible
sets of questions and their prices, so no conversion of the array written
on one designation into an array on the other is assumed.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V)) (K' : Finset (Edge V))
variable (N : Submodule R P) (v₀ : P)
  (sol : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K a x.val)
  (sol' : ∃ x : {v : P | v - v₀ ∈ N}, ∃ a, D.Laws K' a x.val)
  (inc : ((D.overwriteB K).comp N.subtype).ker ≤ ((D.overwriteB K').comp N.subtype).ker)

open scoped NNReal ENNReal
variable {J : Type*} {Y : J → Type*} [∀ j, AddCommGroup (Y j)] [∀ j, Module R (Y j)]
  (q : ∀ j, P →ₗ[R] Y j)
local notation "Q" => (ask (fun v => v - v₀ ∈ N) q)

include inc in
/-- API for Proposition 21.30. A hidden displacement giving zero
in the first effective operator gives zero in the second. -/
theorem overwrite_hidden_mono {U : Submodule R P}
    (h : N ⊓ U ≤ (D.overwriteB K).ker) : N ⊓ U ≤ (D.overwriteB K').ker :=
  fun n hn => inc (show (⟨n, hn.1⟩ : N) ∈ ((D.overwriteB K).comp N.subtype).ker from h hn)

include sol sol' inc

/-- Proposition 21.30, forward direction. Every sufficient set of the
same questions, even an infinite set, works for the second designation. -/
theorem overwrite_selects_subset :
    {S : Set J | Selects (observe Q S) (fun x => (D.overwriteSystem K).Valid x.val)} ⊆
      {S : Set J | Selects (observe Q S) (fun x => (D.overwriteSystem K').Valid x.val)} :=
  fun S h => (D.overwrite_selects_iff K' N v₀ sol' q S).mpr
    (D.overwrite_hidden_mono K K' N inc ((D.overwrite_selects_iff K N v₀ sol q S).mp h))

/-- Proposition 21.30. With the same nonnegative prices, both static
and adaptive costs can only decrease. The empty minimum is infinite. -/
theorem overwrite_costs_anti (c : J → ℝ≥0) :
    staticCost Q (fun x => (D.overwriteSystem K').Valid x.val) c ≤
      staticCost Q (fun x => (D.overwriteSystem K).Valid x.val) c ∧
    adaptiveCost Q (fun x => (D.overwriteSystem K').Valid x.val) c ≤
      adaptiveCost Q (fun x => (D.overwriteSystem K).Valid x.val) c := by
  obtain ⟨hs, ha⟩ := D.overwrite_costs K N v₀ sol q c
  obtain ⟨hs', ha'⟩ := D.overwrite_costs K' N v₀ sol' q c
  rw [hs, hs', ha, ha']
  have h : minCost c (covers q N (D.overwriteB K')) ≤ minCost c (covers q N (D.overwriteB K)) :=
    minCost_mono c fun _ => D.overwrite_hidden_mono K K' N inc
  exact ⟨h, h⟩

/-- The unit-price comparison in Proposition 21.30 also holds as a
count of the questions, including repeated questions on each execution. -/
theorem overwrite_counts_anti :
    staticCount Q (fun x => (D.overwriteSystem K').Valid x.val) ≤
      staticCount Q (fun x => (D.overwriteSystem K).Valid x.val) ∧
    adaptiveCount Q (fun x => (D.overwriteSystem K').Valid x.val) ≤
      adaptiveCount Q (fun x => (D.overwriteSystem K).Valid x.val) := by
  obtain ⟨hs, ha⟩ := D.overwrite_counts K N v₀ sol q
  obtain ⟨hs', ha'⟩ := D.overwrite_counts K' N v₀ sol' q
  rw [hs, hs', ha, ha']
  have h : minCount (covers q N (D.overwriteB K')) ≤ minCount (covers q N (D.overwriteB K)) :=
    minCount_mono fun _ => D.overwrite_hidden_mono K K' N inc
  exact ⟨h, h⟩

end SHIGURE.Ariadne.Network.Primitives
