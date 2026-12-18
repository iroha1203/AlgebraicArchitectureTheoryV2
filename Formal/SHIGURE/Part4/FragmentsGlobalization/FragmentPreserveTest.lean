import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRulesNegative
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentPreserve

/-! # Both tests on a noninvertible arrow in (13.1) -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
namespace Test

attribute [local instance] familyOrder

/-- The image of the collapse passes the tests at every stage, even
though the identity on the same model fails at some stage. -/
theorem compare_tests :
    let s := matched directed
    let F := (comparison s (matchedLimit directed)).hom.toFunctor
    (∀ i, fixedMap Example.prescribed ((leg s i).map (F.map close)) ∧
      joint.allows ((leg s i).map (F.map close))) ∧
    ¬ ∀ i, fixedMap Example.prescribed ((leg s i).map (F.map (𝟙 constantsModel))) ∧
      joint.allows ((leg s i).map (F.map (𝟙 constantsModel))) := by
  dsimp only
  rw [← comparison_allowed _ _ _ _ seen,← comparison_allowed _ _ _ _ seen]
  obtain ⟨_,b,_,_⟩ := @Example.contrast without_law_le_whole
  obtain ⟨_,d⟩ := fails
  exact ⟨⟨b,passes.2⟩,fun h => d h.2⟩

end Test

end SHIGURE.Fragments
