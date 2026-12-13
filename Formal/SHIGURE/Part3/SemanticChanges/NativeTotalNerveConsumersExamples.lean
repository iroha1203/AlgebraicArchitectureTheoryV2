import Formal.SHIGURE.Part3.SemanticChanges.NativeTotalNerveConsumers
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquareBasicExamples

/-! # Boolean comparisons in the degree-one nerve

The noninvertible edge admits a comparison with a theory swap and a state negation.
The same endpoint data fail for two copies of the constant-false edge.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.NativeTotalNerveConsumers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SHIGURE.ConstrainedChanges

namespace OriginalSetExamples
open SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- The original noninvertible constant-false change is an actual degree-one total nerve object. -/
def falseChain : ChangeNerveGroupoid TotalModel 1 := ⟨ComposableArrows.mk₁ changeFalse⟩

/-- The independently chosen constant-true change is another object in the same actual nerve. -/
def trueChain : ChangeNerveGroupoid TotalModel 1 := ⟨ComposableArrows.mk₁ changeTrue⟩

/-- The same original nonidentity λ and state isomorphisms give an actual natural chain comparison. -/
def positiveComparison : falseChain ⟶ trueChain :=
  ⟨ComposableArrows.isoMk₁ comparisons.source.toIso comparisons.target.toIso
    ((comparisons.square_iff changeFalse changeTrue).1 positive_square).symm⟩

/-- Its actual source comparison retains the original nonidentity theory swap. -/
theorem positive_theory : (positiveComparison.iso.app 0).hom.base = theorySwap.hom := rfl

/-- Its state comparison negates the original Boolean point, independently of its theory component. -/
theorem positive_state : (positiveComparison.iso.app 0).hom.fiber.hom.onSort false false = true := rfl

/-- Nerve objects retain noninvertible ordinary arrows rather than replacing them by core arrows. -/
theorem original_edge_noninvertible : ¬ IsIso (changeNerveEdge falseChain 0 1 (by decide)) :=
  changeFalse_not_isIso

/-- The same valid endpoint isomorphisms do not define a nerve comparison when both original ordinary changes stay false. -/
theorem wrong_state_comparison :
    ¬ ∃ f : falseChain ⟶ falseChain,
      f.iso.app 0 = comparisons.source.toIso ∧ f.iso.app 1 = comparisons.target.toIso := by
  rintro ⟨f, left, right⟩
  have square := changeNerveEdge_comparison f 0 1 (by decide)
  change changeFalse ≫ (f.iso.app 1).hom = (f.iso.app 0).hom ≫ changeFalse at square
  rw [left, right] at square
  exact negative_state_square ((comparisons.square_iff changeFalse changeFalse).2 square.symm)

end OriginalSetExamples
end SHIGURE.SemanticChanges.NativeTotalNerveConsumers
