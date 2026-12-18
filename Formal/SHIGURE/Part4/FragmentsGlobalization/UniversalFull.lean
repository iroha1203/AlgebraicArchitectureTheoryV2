import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalCorrection
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual

/-! # The obstruction of the full cotangent complex

## Implementation notes

Use the low-degree comparison with the standard presentation of the
full complex. Computing only with the displayed two-term differential
would leave the identification of the specified Ext class open.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero
variable (a : ℕ → ℤ)
open CountableTower

/-- The actual S-algebra at which the full complex is taken. -/
abbrev family := CommAlgCat.of S A

/-- The coefficient line at the origin, with the action from that point. -/
abbrev line := Cotangent.coefficients family origin (reduce a) (onto a)

/-- The comparison with (13.6) starts with the full normalized complex. -/
def fullIso : Cotangent.extGroup family (line a) 1 ≃+
    LimOne (M := fun _ => ℤ) (doubling ℤ) :=
  (Cotangent.extOne family (line a) G).trans (obstructionIso a)

/-- Recover the original input sequence, with no sign change. -/
theorem full_apply :
    fullIso a (Cotangent.specifiedExt family origin (reduce a) (onto a)) =
      Submodule.Quotient.mk a := by
  rw [Cotangent.specifiedExt_eq family origin (reduce a) (onto a) G]
  change obstructionIso a ((Cotangent.toExtOne family (line a) G).symm
    (Cotangent.toExtOne family (line a) G (atPoint G origin (reduce a) (onto a)))) = _
  rw [AddEquiv.symm_apply_apply,specified]

end SHIGURE.Universal
