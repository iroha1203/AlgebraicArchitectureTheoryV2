import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRulesTest
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingExample

/-! # Rejecting changed operations and maps in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw StrictMatching
namespace Test

/-- The joint fragment omits the inverse Law of the full context. -/
theorem without_law_le_whole : withoutLaw ≤ whole := Set.subset_univ _

/-- Replacing both constants by identities changes the interpretation.
Keeping the constants but omitting the collapse changes the map. -/
theorem fails :
    ¬ joint.accepts ((Selected.readFunctor withoutLaw).obj
      (fullModel.restrict without_law_le_whole)) ∧ ¬ joint.allows (𝟙 constantsModel) := by
  obtain ⟨ha,hb,hc,hd⟩ := @Example.contrast without_law_le_whole
  constructor
  · intro h
    apply hc
    have e := h () le_rfl
    change (Selected.modelRestriction (le_refl withoutLaw)).obj _ = constantsModel at e
    rw [Selected.modelRestriction_id, CategoryTheory.Functor.id_obj] at e
    rw [e]
    exact ha
  · intro h
    apply hd
    have e := h () le_rfl
    change HEq ((Selected.modelRestriction (le_refl withoutLaw)).map (𝟙 constantsModel)) close at e
    rw [Selected.modelRestriction_id, CategoryTheory.Functor.id_map] at e
    change fixedMap Example.prescribed (𝟙 constantsModel)
    rw [eq_of_heq e]
    exact hb

end Test

end SHIGURE.Fragments
