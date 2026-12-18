import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDual

/-! # The kernel and the prescribed reduction in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial TrivSqZeroExt
open scoped DualNumber
variable (a : ℕ → ℤ)

/-- Every integer has a constant lift. -/
theorem onto : Function.Surjective (reduce a) :=
  fun n => ⟨(inl n : DualNumber ℤ),rfl⟩

/-- The second coordinate of a dual number. -/
def component (x : Thick a) : ℤ := (show DualNumber ℤ from x).snd

/-- Each element in the kernel is uniquely a pure infinitesimal. -/
theorem pure {x : Thick a} (h : reduce a x = 0) :
    infinitesimal a (component a x) = x :=
  TrivSqZeroExt.ext h.symm rfl

/-- Two pure infinitesimals agree precisely when the coefficients do. -/
theorem injective : Function.Injective (infinitesimal a) :=
  fun _ _ h => congrArg (component a) h

/-- The kernel of reduction has square zero as an ideal. -/
theorem square_zero : RingHom.ker (reduce a) ^ 2 = ⊥ := by
  apply le_bot_iff.mp
  rw [pow_two,Ideal.mul_le]
  intro x hx y hy
  rw [← pure a (show reduce a x = 0 from hx),← pure a (show reduce a y = 0 from hy)]
  exact Ideal.mem_bot.mpr (inr_mul_inr ℤ _ _)

/-- The first-order equation on such coordinates is the integer equation. -/
theorem equation (x y : ℤ) :
    infinitesimal a x - 2 * infinitesimal a y = infinitesimal a (x - 2*y) := by
  rw [two_mul,two_mul]
  exact ((map_sub (inrHom ℤ ℤ) x (y+y)).trans
    (congrArg ((inrHom ℤ ℤ) x - ·) (map_add (inrHom ℤ ℤ) y y))).symm

end SHIGURE.Universal
