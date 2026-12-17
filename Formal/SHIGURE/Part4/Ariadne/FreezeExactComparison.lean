import Formal.SHIGURE.Part4.Ariadne.FreezeExactFinite
import Mathlib.Algebra.Module.Torsion.Basic

/-! # Standard constructions for the characters of Theorem 11.23

## Implementation notes

The natural-number multiple in `fractions` makes membership definitionally
the exponent condition used by `narrow` and the denominator calculation.
The standard integer torsion subgroup gives the same group.
The formula in `restrictChar` exposes composition with the prescribed
map and keeps the denominator explicit when forming the dual sequence.
It agrees with the standard precomposition homomorphism.
-/

namespace SHIGURE.Ariadne.Freeze

/-- The specified fractions are the standard torsion subgroup. -/
theorem fractions_eq_torsionBy (m : ℕ) :
    fractions m = AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ) := by
  ext x
  exact AddSubgroup.torsionBy.nsmul_iff.symm

/-- The restriction in the dual sequence is standard precomposition. -/
theorem restrictChar_eq_compHom' {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) : restrictChar m f = AddMonoidHom.compHom' f := by
  exact AddMonoidHom.ext fun _ => AddMonoidHom.ext fun _ => rfl

end SHIGURE.Ariadne.Freeze
