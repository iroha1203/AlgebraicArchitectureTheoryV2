import Mathlib.Algebra.Field.ZMod
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartComplete
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartNewton
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareExamples

/-! # Contrasting two systems over the same square-zero extension in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SimpleRoot
universe u v w t r z
open MvPolynomial

open scoped QuotientGroup
open Ideal.Quotient SquareZero
namespace ChartTest

/-- The zero equation loses uniqueness modulo two. -/
theorem two_lifts :
    ¬ ∃! b : Fin 1 → ZMod 4, mk (RingHom.ker modTwo) ∘ b = 0 ∧ value (fun _ => 0) b = 0 :=
  singular (r := (2 : ZMod 4)) (by change modTwo 2 = 0; decide) (by decide)

/-- The same residue vector for X - 2 lifts uniquely. -/
theorem simple_lifts :
    ∃! b : Fin 1 → ZMod 4, mk (RingHom.ker modTwo) ∘ b = 0 ∧
      value (fun _ => X 0 - C 2) b = 0 := by
  apply nilpotent_lift _ (N := (RingHom.ker modTwo)) ⟨2,four_square⟩
  · intro i
    have h : mk (RingHom.ker modTwo) (2 : ZMod 4) = 0 :=
      eq_zero_iff_mem.mpr (by change modTwo 2 = 0; decide)
    rw [eval₂_sub,eval₂_X,eval₂_C,h,Pi.zero_apply,sub_zero]
  · rw [Matrix.det_fin_one,reducedMatrix_apply,map_sub,pderiv_X_self,pderiv_C,
      sub_zero,eval₂_one]
    exact isUnit_one

open IsLocalRing Submodule

/-- In this ring every odd element is a unit. -/
private theorem four_local : IsLocalRing (ZMod 4) :=
  haveI : Fact (1 < (4 : ℕ)) := ⟨by decide⟩
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self (by
    intro x
    have odd : x * x = 1 ∨ (1-x)*(1-x) = 1 := by revert x; decide
    exact odd.imp (fun h => IsUnit.of_mul_eq_one x h) (fun h => IsUnit.of_mul_eq_one _ h))

attribute [local instance] four_local

/-- The maximal ideal is precisely the kernel of reduction. -/
private theorem maximal_four : maximalIdeal (ZMod 4) = RingHom.ker modTwo :=
  (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective modTwo
    (ZMod.castHom_surjective (by decide : 2 ∣ 4)))).symm

/-- A sequence compatible modulo the successive ideal powers is constant
from index 2 onwards because the second power vanishes. -/
private theorem complete_four : IsAdicComplete (maximalIdeal (ZMod 4)) (ZMod 4) where
  haus' x h := by
    have e : maximalIdeal (ZMod 4) ^ 2 = ⊥ := maximal_four.symm ▸ four_square
    simpa only [e, bot_smul, SModEq.bot] using h 2
  prec' f h := by
    refine ⟨f 2,fun n => ?_⟩
    rcases le_total n 2 with a | b
    · exact h a
    · have e : maximalIdeal (ZMod 4) ^ 2 = ⊥ := maximal_four.symm ▸ four_square
      have t := h b
      rw [e, bot_smul, SModEq.bot] at t
      rw [t]

attribute [local instance] complete_four

/-- Recover the same prescribed solution by the complete local argument. -/
theorem complete_simple_lifts :
    ∃! b : Fin 1 → ZMod 4, mk (RingHom.ker modTwo) ∘ b = 0 ∧
      value (fun _ => X 0 - C 2) b = 0 := by
  apply complete_lift _ maximal_four.ge
  · intro i
    have h : mk (RingHom.ker modTwo) (2 : ZMod 4) = 0 :=
      eq_zero_iff_mem.mpr (by change modTwo 2 = 0; decide)
    rw [eval₂_sub,eval₂_X,eval₂_C,h,Pi.zero_apply,sub_zero]
  · rw [Matrix.det_fin_one,reducedMatrix_apply,map_sub,pderiv_X_self,pderiv_C,
      sub_zero,eval₂_one]
    exact isUnit_one

end ChartTest

end SHIGURE.SimpleRoot
