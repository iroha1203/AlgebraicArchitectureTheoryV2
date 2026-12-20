import Formal.SHIGURE.Part6.OverwritePareto.Network.System
import Formal.SHIGURE.Part6.RepairObservation.Linear.Static
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # Prescribed overwrites with no soluble input

## Implementation notes

The final assertion of Theorem 21.28 uses the negative case of the
physical law test. The input may be any family and the reading menu
may even be nonlinear. No point of the family is needed to build the
rule which returns failure at the empty history.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open Correction Query Query.Decision
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open scoped NNReal ENNReal
variable (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

include align in
/-- The unique valid concrete output at an input where every physical
substitution fails is the failure symbol, even for an empty designation. -/
theorem overwrite_valid_iff_none (v : P) (bad : ¬ ∃ a, D.Laws K a v)
    (z : Option (↥K → A)) :
    (D.overwriteSystem K).Valid v z ↔ z = none := by
  cases z with
  | none => exact iff_of_true ((D.overwrite_valid_none K align v).mpr bad) rfl
  | some a =>
    rw [D.overwrite_valid_some K align]
    exact iff_of_false (fun h => bad ⟨a, h⟩) (by simp)

variable {U : Set P} (bad : ∀ x : U, ¬ ∃ a, D.Laws K a x.val)
  {J : Type*} {Y : J → Type*} (q : ∀ j, U → Y j) (c : J → ℝ≥0)

include align bad

/-- Theorem 21.28. A common failure answer at the empty observation
and a rule stopping immediately with that answer are both correct. -/
theorem overwrite_impossible :
    Selects (observe q (∅ : Finset J)) (fun x => (D.overwriteSystem K).Valid x.val) ∧
      Correct q (fun x => (D.overwriteSystem K).Valid x.val) (fun _ => some (.inr none)) ∧
      worstCost q (fun _ => some (.inr (none : Option (↥K → A)))) c = 0 := by
  have ok (x : U) := (D.overwrite_valid_none K align x.val).mpr (bad x)
  refine ⟨⟨fun _ => none, ok⟩, fun x => ⟨[], none, .stop rfl, ok x⟩,
    bot_unique (worstCost_le_iff.mpr ?_)⟩
  intro x js z run
  rw [(run.unique (Runs.stop (z := none) rfl)).1, runCost_nil]
  exact le_rfl

/-- The all-impossible case of Theorem 21.28 has optimal cost and
query count zero, irrespective of the effective input kernel. -/
theorem overwrite_impossible_costs :
    staticCost q (fun x => (D.overwriteSystem K).Valid x.val) c = 0 ∧
      adaptiveCost q (fun x => (D.overwriteSystem K).Valid x.val) c = 0 ∧
      staticCount q (fun x => (D.overwriteSystem K).Valid x.val) = 0 ∧
      adaptiveCount q (fun x => (D.overwriteSystem K).Valid x.val) = 0 := by
  obtain ⟨sel, hc, cost⟩ := D.overwrite_impossible K align bad q c
  have ok (x : U) := (D.overwrite_valid_none K align x.val).mpr (bad x)
  refine ⟨bot_unique ?_, bot_unique ((hc.adaptiveCost_le c).trans cost.le),
    staticCount_constant q none ok, adaptiveCount_zero q none ok⟩
  have price := minCost_le (P := fun S : Finset J =>
    Selects (observe q S) (fun x => (D.overwriteSystem K).Valid x.val)) c (s := ∅) sel
  rw [setCost_eq_coe, Finset.sum_empty, ENNReal.coe_zero] at price
  exact price

end SHIGURE.Ariadne.Network.Primitives
