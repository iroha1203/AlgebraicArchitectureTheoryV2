import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRules

/-! # Detection on complete supports in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

variable (R : Rules.{u,v} P) {c : DeclarationCover U}

/-- Every object satisfying all stage conditions meets the global ones. -/
theorem Rules.accepts_iff (hv : R.visible c) (A : Native U) :
    R.accepts A ↔ ∀ i, R.accepts ((Selected.modelRestriction (c.subset i)).obj A) := by
  refine ⟨fun h i => R.restrict _ h, fun h j a => ?_⟩
  obtain ⟨i,b⟩ := hv j a
  rw [← Selected.modelRestriction_comp (c.subset i) b]
  exact h i j b

/-- Include the endpoints when detecting conditions on a global map. -/
theorem Rules.allows_iff (hv : R.visible c) {A B : Native U} (f : A ⟶ B) :
    R.allows f ↔ ∀ i, R.allows ((Selected.modelRestriction (c.subset i)).map f) := by
  refine ⟨fun h i => R.restrict_map _ h, fun h j a => ?_⟩
  obtain ⟨i,b⟩ := hv j a
  rw [← Selected.modelRestriction_comp (c.subset i) b]
  exact h i j b

end SHIGURE.Fragments
