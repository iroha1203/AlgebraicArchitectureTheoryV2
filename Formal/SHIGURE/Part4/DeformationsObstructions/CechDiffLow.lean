import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffData
import Mathlib.Algebra.BigOperators.Fin

/-! # Sign conventions through degree two in Section 12.4 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} (M : Coeff.{u,v,w} U) {n : ℕ}

/-- The difference on an ordered pair has the later index first. -/
theorem delta_zero (x : Cochains M 0) (s : Simplex I 1) :
    delta M 0 x s = component M s 0 x - component M s 1 x := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ,sub_eq_add_neg]

/-- The triple equation for the differences of lifts in Theorem 12.5. -/
theorem delta_one (x : Cochains M 1) (s : Simplex I 2) :
    delta M 1 x s = component M s 0 x - component M s 1 x + component M s 2 x := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]

/-- The quadruple equation for automorphisms in Proposition 12.7. -/
theorem delta_two (x : Cochains M 2) (s : Simplex I 3) :
    delta M 2 x s = component M s 0 x - component M s 1 x +
      component M s 2 x - component M s 3 x := by
  rw [delta_apply]
  simp [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]

end SHIGURE.Cech
