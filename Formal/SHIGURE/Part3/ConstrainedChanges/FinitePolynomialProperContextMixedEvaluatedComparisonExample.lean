import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextMixedEvaluatedIdentity

/-! # The actual mixed comparison on the chosen nonflat matrix witness -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory PolynomialIndexedCoefficients

/-- The actual mixed comparison on the chosen original identity preserves
its subset witness under ℤ/4 → ℤ/2. -/
theorem properModFour_nonflat_mixed_identity_comparison_witness :
    (letI := modFourToModTwoAlgebra; ¬ Module.Flat (ZMod 4) (ZMod 2)) ∧
    (properModFourMixedEvaluatedComparison.hom.app properModFourMixedEvaluatedIdentity).snd =
      𝟙 properModFourMixedEvaluatedIdentity.snd :=
  ⟨modFourToModTwo_not_flat, rfl⟩

/-- The strict image of the actual comparison also keeps the same subset witness. -/
theorem properModFour_nonflat_mixed_identity_strict_comparison_witness :
    (properModFourMixedStrictComparison.hom.app properModFourMixedEvaluatedIdentity).snd =
      𝟙 properModFourMixedEvaluatedIdentity.snd := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
