import Formal.SHIGURE.Part4.DeformationsObstructions.MultiIso
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiArithmetic
import Mathlib.Data.ZMod.Basic

/-! # Mixed terms in characteristic two

Setting 12.15 extracts coefficients from independent parameters. In the
three-parameter quotient of Theorem 12.16 over the field with two elements,
the two cross terms in a square cancel even though each is nonzero.
-/

namespace SHIGURE.Mixed.Test

/-- Concrete check for Setting 12.15 over `ZMod 2`. The square of the sum
loses the mixed term, whose coefficient in the product is one. -/
theorem parameter_add_sq_eq_zero_and_mul_ne_zero :
    (parameter (ZMod 2) (0 : Fin 3) + parameter (ZMod 2) (1 : Fin 3)) ^ 2 = 0 ∧
    parameter (ZMod 2) (0 : Fin 3) * parameter (ZMod 2) (1 : Fin 3) ≠ 0 := by
  constructor
  · have h₂ : (2 : Variables (ZMod 2) 3) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (Variables (ZMod 2) 3)) 2,
        show (2 : ZMod 2) = 0 by decide, map_zero]
    rw [add_sq, pow_two, pow_two, square, square, h₂, zero_mul, zero_mul, add_zero, add_zero]
  · intro h
    have he := congrArg (tripleIso (ZMod 2)) h
    rw [map_mul, tripleIso_apply, tripleIso_apply, map_zero] at he
    change pack₃ (0 : ZMod 2) 1 0 0 0 0 0 0 * pack₃ 0 0 1 0 0 0 0 0 =
      pack₃ 0 0 0 0 0 0 0 0 at he
    rw [pack₃_mul, pack₃_eq] at he
    have hij := he.2.2.2.2.1
    simp only [zero_mul, one_mul, zero_add, add_zero] at hij
    exact one_ne_zero hij

end SHIGURE.Mixed.Test
