import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatLow
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorExamples

/-! # A nonzero connecting morphism killed by flat extension (Theorem 12.9) -/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory
open scoped nonZeroDivisors

/-- For the sequence of multiplication by two, the comparison square takes
a nonzero low boundary to zero over the rationals. -/
theorem rational_boundary :
    letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
    let X := ModuleCat.of ℤ (ZMod 2)
    low X modTwoSequence_shortExact ≠ 0 ∧
      imageLow ℚ X (extend ℤ ℚ) (extendExact ℚ modTwoSequence_shortExact) = 0 := by
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
  intro X
  refine ⟨connecting_modTwo_ne_zero, ?_⟩
  rw [← cancel_epi (torChange ℚ (resolution X) modTwoSequence.X₃ 1).hom,
    ← torChange_connecting ℚ X modTwoSequence_shortExact, Limits.comp_zero]
  exact rational_example.2.eq_of_src _ _

end SHIGURE.DerivedTensor.FlatChange
