import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRules
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentCollapseTest

/-! # A rule referring to both unary symbols in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Test

attribute [local instance] familyOrder

/-- The model with both constant operations. -/
def constantsModel := (Selected.readFunctor withoutLaw).obj primitiveModel

/-- Read the whole pair of operations and the specified arrow in a single test. -/
def joint : Rules.{0,0} presentation where
  Index := Unit
  support _ := withoutLaw
  obj _ A := A = constantsModel
  map _ {_ _} f := HEq f close

/-- The joint requirement can be inspected at the union stage. -/
theorem seen : joint.visible family := by
  intro i _
  refine ⟨(Set.univ : Set Bool), ?_⟩
  rintro d ⟨j,h⟩
  exact ⟨⟨j,Set.mem_univ _⟩,h⟩

/-- Covering each name separately would fail this test of visibility. -/
theorem unseen : ¬ joint.visible primitiveCover := by
  intro k
  obtain ⟨i,hi⟩ := k () le_rfl
  have a := hi (show Declaration.total false ∈ withoutLaw.declarations from
    ⟨false,Or.inr rfl⟩)
  have b := hi (show Declaration.total true ∈ withoutLaw.declarations from
    ⟨true,Or.inr rfl⟩)
  change Declaration.total false ∈ (piece i).declarations at a
  change Declaration.total true ∈ (piece i).declarations at b
  simp [piece] at a b
  exact Bool.false_ne_true (a.trans b.symm)

/-- The tested object and collapse are admitted. -/
theorem passes : joint.accepts constantsModel ∧ joint.allows close := by
  constructor
  · intro _ a
    change (Selected.modelRestriction (le_refl withoutLaw)).obj constantsModel = constantsModel
    rw [Selected.modelRestriction_id]
    rfl
  · intro _ a
    change HEq ((Selected.modelRestriction (le_refl withoutLaw)).map close) close
    rw [Selected.modelRestriction_id]
    rfl

end Test

end SHIGURE.Fragments
