import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAugmentation

/-! # Sign checks at the first generator of the resolution

Proposition 13.7(4). Testing at the initial generator makes a sign error in the
specified augmentation visible in the localization.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory Dyadic
namespace Resolution

/-- The first generator gives minus one. -/
theorem initial : augment ((changesIso ℤ).inv (e ℤ 0)) = -1 := by
  rw [augment_e,pow_zero]

/-- Using the positive augmentation instead would reverse the sign. -/
theorem not_positive : augment ((changesIso ℤ).inv (e ℤ 0)) ≠ fraction (e ℤ 0) := by
  rw [initial,fraction_e,pow_zero]
  intro h
  have : (-1 : ℚ) = 1 := congrArg Subtype.val h
  norm_num at this

end Resolution

end SHIGURE.Universal
