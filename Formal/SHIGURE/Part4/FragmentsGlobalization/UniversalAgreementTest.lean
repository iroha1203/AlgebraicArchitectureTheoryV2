import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAgreement

/-! # The two specified extension classes for alternating and zero input -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero

namespace Test
open CountableTower

/-- Nonvanishing already in the full cotangent Ext group. -/
theorem full_nonzero :
    Cotangent.specifiedExt family origin (reduce alternating) (onto alternating) ≠ 0 := by
  intro h
  have k := full_apply alternating
  rw [h,map_zero] at k
  exact alternating_class_ne_zero k.symm

/-- The actual primitive extension for the alternating input cannot split. -/
theorem primitive_nonzero : (Dyadic.Extension.short_exact alternating).extClass ≠ 0 := by
  rw [← agrees,ne_eq,map_eq_zero_iff _ (agreement alternating).injective]
  exact full_nonzero

/-- Zero input yields a trivial obstruction in the full complex. -/
theorem full_zero :
    Cotangent.specifiedExt family origin (reduce (fun _ => 0)) (onto (fun _ => 0)) = 0 := by
  apply (fullIso (fun _ => 0)).injective
  rw [full_apply,map_zero]
  exact zero_class ℤ

end Test

end SHIGURE.Universal
