import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! # Localizations of the integers on the cover in Example 12.8

## Implementation notes

Use mathlib's localization inside the rational field. This retains
the universal property of the principal localization and makes both
restrictions literal inclusions. Separate abstract localization types
would require additional embeddings to compute the first coordinate
of the difference in (13.5).
-/

noncomputable section
namespace SHIGURE.Alternating

universe u v w


open nonZeroDivisors

/-- Powers of a nonzero integer are valid denominators. -/
theorem denominators (d : ℤ) [NeZero d] : Submonoid.powers d ≤ (ℤ⁰) := by
  rintro a ⟨n,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (NeZero.ne d))

/-- The localization inside the common fraction field. -/
abbrev away (d : ℤ) [NeZero d] : Subalgebra ℤ ℚ :=
  Localization.subalgebra.ofField ℚ (Submonoid.powers d) (denominators d)

/-- The concrete subring represents the actual principal localization. -/
theorem localization (d : ℤ) [NeZero d] : IsLocalization.Away d (away d) :=
  inferInstanceAs (IsLocalization (Submonoid.powers d) (away d))

/-- The coordinates are fractions with one power in the denominator. -/
theorem mem_away (d : ℤ) [NeZero d] (x : ℚ) :
    x ∈ away d ↔ ∃ a : ℤ, ∃ n : ℕ, x = (a : ℚ) / (d : ℚ)^n := by
  constructor
  · rintro ⟨a,b,⟨n,rfl⟩,hx⟩
    exact ⟨a,n,by simpa [div_eq_mul_inv] using hx⟩
  · rintro ⟨a,n,rfl⟩
    exact ⟨a,d^n,⟨n,rfl⟩,by simp [div_eq_mul_inv]⟩

end SHIGURE.Alternating
