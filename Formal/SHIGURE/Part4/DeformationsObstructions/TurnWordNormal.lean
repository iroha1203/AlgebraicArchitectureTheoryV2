import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordKernel

/-! # Normal forms in the semantic quotient of Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
open FreeAbelianGroup

/-- A supported letter as a class in the semantic quotient. -/
def letter (x : atoms m A) : FreeAbelianGroup (atoms m A) ⧸ relations m A :=
  QuotientAddGroup.mk' _ (of x)

/-- The empty action has zero class. -/
theorem letter_one : letter (1 : atoms m A) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr of_identity

/-- The product relation gives the sum formula in the generated quotient. -/
theorem letter_mul (x y : atoms m A) : letter (x * y) = letter x + letter y := by
  have e : QuotientAddGroup.mk' (relations m A) (of x + of y - of (x * y)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (of_product x y)
  rw [map_sub,map_add,sub_eq_zero] at e
  exact e.symm

/-- Inverses are recovered from the two generating relations. -/
theorem letter_inv (x : atoms m A) : letter x⁻¹ = -letter x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← letter_mul,inv_mul_cancel,letter_one]

/-- Every word has the class of the one atom obtained by actual composition. -/
theorem normal (w : FreeAbelianGroup (atoms m A)) :
    QuotientAddGroup.mk' (relations m A) w = letter (perform m A w).toMul := by
  induction w using FreeAbelianGroup.induction_on with
  | C0 => rw [map_zero,map_zero,toMul_zero,letter_one]
  | C1 x => rw [perform_of]; rfl
  | Cn x ih => rw [map_neg,map_neg,toMul_neg,letter_inv,ih]
  | Cp x y hx hy => rw [map_add,map_add,toMul_add,letter_mul,hx,hy]

end Graph
end SHIGURE.Rotation
