import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsExample

/-! # Independent module charts in the coefficient axis of Theorem 10.6

Read the rank-one and rank-two rational charts directly on the ordered
pairs. The zero endomorphism still satisfies the square and cannot be
identified with an invertible map.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Example
open CategoryTheory SchemeDescent SchemeDescent.EffectiveExamples Nerve

/-- Restriction to the actual pair family on the given rational cover. -/
def presentation := encode quasiCoherentModulesPseudofunctor rationalAffineCover.cover.f

/-- Both the identity and the noninvertible zero endomorphism survive. -/
theorem nerve_contrast :
    IsIso (presentation.map (𝟙 charts)) ∧ ¬ IsIso (presentation.map zeroEnd) := by
  letI : presentation.IsEquivalence := encode_isEquivalence _ _
  exact ⟨inferInstance, fun _ => contrast.2 (isIso_of_reflects_iso zeroEnd presentation)⟩

end SHIGURE.CoeffPairs.Example
