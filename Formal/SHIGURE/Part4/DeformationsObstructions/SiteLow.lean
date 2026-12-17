import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCochains
import Mathlib.Algebra.BigOperators.Fin

/-! # Sign conventions through degree two in Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})

/-- The difference on an ordered pair has the later index first. -/
theorem delta_zero (x : Cochains N M 0) (s : Fin 2 → I) :
    delta N M 0 x s = component N M s 0 x - component N M s 1 x := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ,sub_eq_add_neg]

/-- The triple equation for the differences of lifts in Theorem 12.13. -/
theorem delta_one (x : Cochains N M 1) (s : Fin 3 → I) :
    delta N M 1 x s = component N M s 0 x - component N M s 1 x + component N M s 2 x := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]

/-- The quadruple equation for Section 12.7. -/
theorem delta_two (x : Cochains N M 2) (s : Fin 4 → I) :
    delta N M 2 x s = component N M s 0 x - component N M s 1 x +
      component N M s 2 x - component N M s 3 x := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]

end SHIGURE.SiteCech
