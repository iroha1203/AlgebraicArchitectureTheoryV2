import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAmbient

/-! # The square-zero coefficient line over the integers -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero
variable (a : ℕ → ℤ)

/-- Read the integer coordinate of a coefficient. -/
def integer : (E a).Cotangent →+ ℤ where
  toFun x := component a (includeCoeff (square a) x)
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

/-- Returning to the infinitesimal gives the actual value in the square-zero ring. -/
theorem recover_integer (x : (E a).Cotangent) :
    infinitesimal a (integer a x) = includeCoeff (square a) x :=
  pure a (reduce_coeff (square a) x)

/-- The coefficient line retains all integers and only those integers. -/
def coefficient : (E a).Cotangent ≃+ ℤ := by
  refine AddEquiv.ofBijective (integer a) ⟨?_,?_⟩
  · intro x y h
    apply includeCoeff_injective (square a)
    rw [← recover_integer,← recover_integer a y,h]
  · intro n
    let x : (E a).ker := ⟨infinitesimal a n,rfl⟩
    refine ⟨Extension.Cotangent.mk x,injective a ?_⟩
    rw [recover_integer,includeCoeff_mk]

/-- The actual conormal map at zero gives the original sequence. -/
theorem coefficient_apply (n : ℕ) :
    coefficient a (Extension.Cotangent.map (ambient a) (classAt n)) = a n := by
  apply injective a
  exact (recover_integer a _).trans (residual a n)

end SHIGURE.Universal
