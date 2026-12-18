import Formal.SHIGURE.Part4.DeformationsObstructions.MultiRead
import Mathlib.Data.ZMod.Basic

/-! # Nonzero mixed coefficients in characteristic two for Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w


namespace Test
open MvPolynomial

/-- Over the field of order two the coefficient of the first two
directions on the square-free quadratic is still one. -/
theorem binary :
    (terms (0 : Fin 2 → ZMod 2) (X 0 * X 1)).b ![1,0] ![0,1] = 1 := by
  have h := read_pair (0 : Fin 2 → ZMod 2) (X 0 * X 1) ![1,0] ![0,1]
  rw [map_mul,aeval_X,aeval_X,pairAt_apply,pairAt_apply,pack₂_mul,pack₂_eq] at h
  exact h.2.2.2.symm.trans (by decide)

/-- Three distinct directions on the square-free cubic also give
one, even though the factorial of three vanishes. -/
theorem ternary :
    (terms (0 : Fin 3 → ZMod 2) (X 0 * X 1 * X 2)).c ![1,0,0] ![0,1,0] ![0,0,1] = 1 := by
  have h := read_triple (0 : Fin 3 → ZMod 2) (X 0 * X 1 * X 2) ![1,0,0] ![0,1,0] ![0,0,1]
  rw [map_mul,map_mul,aeval_X,aeval_X,aeval_X,tripleAt_apply,tripleAt_apply,tripleAt_apply,
    pack₃_mul,pack₃_mul,pack₃_eq] at h
  exact h.2.2.2.2.2.2.2.symm.trans (by decide)

/-- A nonzero constant coefficient cannot be a linear function of a
direction, so mere symmetry does not establish Setting 12.15. -/
theorem constant_not_form :
    ¬ Terms.Form (fun _ : Unit → ZMod 2 => (1 : ZMod 2)) := by
  intro h
  exact one_ne_zero h.zero

/-- Even though the higher terms vanish, a constant first coefficient
violates the linearity condition in the three-term expansion. -/
theorem not_symmetric :
    ¬ (Terms.mk (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 0) :
      Terms Unit (ZMod 2)).Symmetric :=
  fun h => constant_not_form h.first

/-- The zero terms satisfy the symmetry laws but do not expand the
coordinate polynomial at the origin. -/
theorem missing_direction :
    ¬ (Terms.empty Unit (ZMod 2)).Expands 0 (X ()) := by
  intro h
  have e := h.two (fun _ => 1) 0 0
  rw [aeval_X,pairAt_apply,pack₂_eq] at e
  exact one_ne_zero (α := ZMod 2) e.2.1

end Test

end SHIGURE.Mixed
