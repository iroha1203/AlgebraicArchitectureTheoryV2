import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFamily

/-! # Reindexing the actual family of changes

## Implementation notes

The two actions have identical endpoints and arrows. Their
coherence is tested on both legs of the original comparison
square, including the functor laws of the coefficient tests.
-/

universe b h i hi j hj v u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory SemanticChanges

variable {B : Type b} [Category.{h} B] (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
    {A : Type*} [Category* A] (T : A ⥤ B)

/-- Construction 8.8. Reindexing the change groupoid or taking
changes after reindexing models gives the same transport up to
the identity comparison with its actual coherence laws. -/
def reindexChanges :
    FamilyComparison (T.toPseudoFunctor.comp (changeFamily M))
      (changeFamily (T.toPseudoFunctor.comp M)) where
  app _ := 𝟭 _
  naturality _ := Iso.refl _
  unit a x := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    apply Core.hom_ext
    apply Arrow.hom_ext <;>
      simp [Pseudofunctor.comp_mapId, Functor.toPseudoFunctor_mapId,
        PrelaxFunctor.map₂Iso_eqToIso, changeFamily, mapChangesIso, mapChangesId]
  composition f g x := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ (mapChanges (M.map (T.map g).toLoc).toFunctor).map (𝟙 _)
    rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    apply Core.hom_ext
    apply Arrow.hom_ext <;>
      simp [Pseudofunctor.comp_mapComp, Functor.toPseudoFunctor_mapComp,
        PrelaxFunctor.map₂Iso_eqToIso, changeFamily, mapChangesIso, mapChangesComp]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
