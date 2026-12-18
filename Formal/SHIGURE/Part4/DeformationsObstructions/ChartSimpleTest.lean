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

end ChartTest

end SHIGURE.SimpleRoot
