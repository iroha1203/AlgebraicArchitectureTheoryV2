import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFunctionals
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDifferential
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalQuotient

/-! # The signed correction map of Theorem 12.2 -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero
variable (a : ℕ → ℤ)

open CountableTower Conormal

/-- Use the presentation action on the differentials of A. -/
local instance forms : Module A G.toExtension.CotangentSpace := formModule G

/-- The correction term is minus the original doubling difference. -/
theorem correction (u : G.toExtension.CotangentSpace →ₗ[A] (E a).Cotangent) :
    values a conormalBasis (dual G.toExtension (E a).Cotangent u) =
      -shiftDifference (M := fun _ => ℤ) (doubling ℤ) (values a G.cotangentSpaceBasis u) := by
  funext n
  rw [values_apply,basis_apply]
  change coefficient a (u (G.toExtension.cotangentComplex (classAt n))) =
    -(values a G.cotangentSpaceBasis u n -
      doubling ℤ n (values a G.cotangentSpaceBasis u (n+1)))
  rw [differential,map_add,map_neg,map_add,map_add,map_neg,map_add,doubling_apply,
    two_mul,values_apply,values_apply]
  abel

/-- The full quotient of all residuals by all corrections. -/
def obstructionIso : Obstruction G.toExtension (E a).Cotangent ≃+
    LimOne (M := fun _ => ℤ) (doubling ℤ) :=
  signedQuotient _ (values a G.cotangentSpaceBasis) (values a conormalBasis) (correction a)

/-- The pointwise obstruction of Theorem 12.2 is the class of the input itself. -/
theorem specified :
    obstructionIso a (atPoint G origin (reduce a) (onto a)) = Submodule.Quotient.mk a := by
  rw [atPoint_eq G origin (reduce a) (onto a) (ambient a)]
  exact (signedQuotient_apply _ _ _ (correction a) _).trans
    (congrArg Submodule.Quotient.mk (values_residual a))

end SHIGURE.Universal
