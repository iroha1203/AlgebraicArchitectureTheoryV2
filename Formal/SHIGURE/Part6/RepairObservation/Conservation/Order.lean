import Formal.SHIGURE.Part6.RepairObservation.Conservation.Filtration

/-! # Multiplication of the three orders in Theorem 21.17

## Implementation notes

Counting a submodule and its quotient twice uses the actual filtration.
The middle order is rewritten by the injective map on cohomology. That
division requires only that the smaller cohomology group be finite.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable (U G Z : Submodule k V)

/-- Product of the three successive orders in the common quotient. -/
theorem filtration_order (h : G ≤ Z) :
    Nat.card (layer U G) * Nat.card (middle U G Z) * Nat.card (last U Z) = Nat.card (V ⧸ U) := by
  have e := Submodule.comapSubtypeEquivOfLe (filtration U G Z h).2.1
  rw [← Nat.card_congr e.toEquiv]
  exact (congrArg (· * Nat.card (last U Z))
    (Submodule.card_eq_card_quotient_mul_card (firstInSecond U G Z)).symm).trans
      (Submodule.card_eq_card_quotient_mul_card (layer U Z)).symm

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]

/-- The smaller cohomology group is counted exactly once in the denominator. -/
theorem quotient_order [Finite B] (j : B →ₗ[k] A) (hj : Function.Injective j) :
    Nat.card (A ⧸ j.range) = Nat.card A / Nat.card B := by
  rw [Submodule.card_eq_card_quotient_mul_card j.range,
    ← Nat.card_congr (LinearEquiv.ofInjective j hj).toEquiv, Nat.mul_div_cancel_left]
  exact Nat.card_pos

/-- Product law after identifying all four terms of the filtration. -/
theorem product [Finite B] {P Q T : Type*} (h : G ≤ Z) (j : B →ₗ[k] A)
    (hj : Function.Injective j) (param : P ≃ layer U G)
    (classes : middle U G Z ≃ (A ⧸ j.range))
    (test : last U Z ≃ Q) (frozen : (V ⧸ U) ≃ T) :
    Nat.card P * (Nat.card A / Nat.card B) * Nat.card Q = Nat.card T := by
  rw [Nat.card_congr param, ← quotient_order j hj, ← Nat.card_congr classes,
    ← Nat.card_congr test, ← Nat.card_congr frozen]
  exact filtration_order U G Z h

end SHIGURE.Ariadne.Conservation
