import Formal.SHIGURE.Part5.Numbering.NumberValuation
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # The function field of the punctured line in Example 20.11

## Implementation notes

Use localization at the powers of X for the Laurent ring and localization
at all nonzero polynomials for the rational function field. This identifies
the Laurent coordinate at the generic point with the rational variable
of the height-one valuation calculation.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open Polynomial SHIGURE.Diagnostic.Numbering
variable (k : Type*) [Field k]

/-- The canonical inclusion of Laurent polynomials into k(t). -/
def toRational : LaurentPolynomial k →+* RatFunc k :=
  IsLocalization.Away.lift (g := algebraMap k[X] (RatFunc k)) (X : k[X])
    (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero)

/-- On ordinary polynomials this is the standard inclusion. -/
theorem toRational_poly (f : k[X]) :
    toRational k (toLaurent f) = algebraMap k[X] (RatFunc k) f :=
  IsLocalization.Away.lift_eq _ _ _

/-- In particular t maps to the rational variable. -/
theorem toRational_parameter : toRational k (parameter k) = RatFunc.X := by
  rw [parameter, ← Polynomial.toLaurent_X, toRational_poly, RatFunc.algebraMap_X]

/-- The canonical Laurent map is injective. -/
theorem toRational_injective : Function.Injective (toRational k) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (X : k[X]))]
  intro f g
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent,
    toRational_poly, toRational_poly, Polynomial.toLaurent_injective.eq_iff,
    (RatFunc.algebraMap_injective k).eq_iff]

/-- The displayed inclusion makes k(t) a fraction field of the Laurent ring. -/
theorem rational_fraction_field :
    letI := (toRational k).toAlgebra
    IsFractionRing (LaurentPolynomial k) (RatFunc k) := by
  letI := (toRational k).toAlgebra
  letI : FaithfulSMul (LaurentPolynomial k) (RatFunc k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (toRational_injective k)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,h⟩ := IsFractionRing.div_surjective (A := k[X]) z
  refine ⟨toLaurent x, toLaurent y, ?_⟩
  change z = toRational k (toLaurent x) / toRational k (toLaurent y)
  rw [toRational_poly, toRational_poly, h]

end SHIGURE.Query.Geometric
