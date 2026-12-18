import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFull
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicIso

/-! # The same specified class for the two extension problems -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero
variable (a : ℕ → ℤ)
open CountableTower

open Protocol.Prefix

/-- Compare the full cohomology in degree one with the original row complex. -/
def rowsIso : Cotangent.extGroup family (line a) 1 ≃+ globalComplex.homology 1 :=
  (fullIso a).trans quotientIso.toAddEquiv

/-- The residual enters the row complex with its positive sign. -/
theorem rows_apply :
    rowsIso a (Cotangent.specifiedExt family origin (reduce a) (onto a)) = classMap a :=
  (congrArg quotientIso (full_apply a)).trans (quotient_apply a)

/-- Compare the two actual Ext groups via the row complex. -/
def agreement : Cotangent.extGroup family (line a) 1 ≃+ Dyadic.ExtComparison.Classes :=
  (rowsIso a).trans Dyadic.ExtComparison.comparison.toAddEquiv

/-- The specified obstruction maps to the extension defined by the original adapters. -/
theorem agrees :
    agreement a (Cotangent.specifiedExt family origin (reduce a) (onto a)) =
      (Dyadic.Extension.short_exact a).extClass :=
  (congrArg Dyadic.ExtComparison.comparison (rows_apply a)).trans
    (Dyadic.ExtComparison.comparison_apply a)

end SHIGURE.Universal
