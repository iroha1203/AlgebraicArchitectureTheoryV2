import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! # The affine base and its two strata in Example 21.14

## Implementation notes

Work over the indicated localization of the polynomial ring. The inverse
of the fixed-loop coefficient is the distinguished localization fraction.
Evaluation at zero and the generic point exhibit both strata over every
base field, including the field of two elements.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization
open Polynomial
variable (k : Type*) [Field k]

/-- Coordinate ring of the affine base of Example 21.14. -/
abbrev Base := Localization.Away (1 - X : k[X])

/-- The chosen base is of finite type over the given field. -/
theorem finite_type_base : Algebra.FiniteType k (Base k) := inferInstance

/-- The structural parameter t. -/
def parameter : Base k := algebraMap k[X] (Base k) X

/-- The inverse used on the fixed loop is a regular function. -/
def inverse : Base k := IsLocalization.Away.invSelf (1 - X : k[X])

/-- The localization makes the fixed transport invertible on the entire base. -/
theorem inverse_spec : (1 - parameter k) * inverse k = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := Base k) (1 - X : k[X])
  rw [map_sub, map_one] at h
  exact h

/-- Evaluation at the origin extends across the specified localization. -/
def evaluateZero : Base k →+* k :=
  IsLocalization.Away.lift (g := evalRingHom (0 : k)) (1 - X : k[X]) (by simp)

/-- A point where the structural coefficient is zero. -/
def origin : PrimeSpectrum (Base k) :=
  ⟨RingHom.ker (evaluateZero k), RingHom.ker_isPrime _⟩

/-- The structural scalar at a point, known before asking any questions. -/
def scalar (p : PrimeSpectrum (Base k)) : p.asIdeal.ResidueField :=
  algebraMap (Base k) p.asIdeal.ResidueField (parameter k)

/-- The indicated point lies on the zero stratum. -/
theorem origin_zero : scalar k (origin k) = 0 := by
  rw [scalar, Ideal.algebraMap_residueField_eq_zero]
  change evaluateZero k (parameter k) = 0
  simp [evaluateZero, parameter]

/-- The inverted polynomial is nonzero, so localization preserves the
nonvanishing of the indeterminate at the generic point. -/
theorem denominator_ne : (1 - X : k[X]) ≠ 0 := by
  intro h
  have he := congrArg (evalRingHom (0 : k)) h
  simp at he

/-- The generic point exists without requiring a second rational point. -/
def generic : PrimeSpectrum (Base k) := by
  letI : IsDomain (Base k) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne k))
  exact ⟨⊥, Ideal.isPrime_bot⟩

/-- The generic point belongs to the nonzero stratum, even in characteristic two. -/
theorem generic_nonzero : scalar k (generic k) ≠ 0 := by
  rw [scalar, Ne, Ideal.algebraMap_residueField_eq_zero]
  change parameter k ≠ 0
  intro h
  apply X_ne_zero (R := k)
  apply IsLocalization.injective (Base k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne k))
  rw [map_zero]
  exact h

end SHIGURE.Ariadne.Specialization
