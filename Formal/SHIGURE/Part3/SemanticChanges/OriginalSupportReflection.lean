import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.EqToHom

/-! # Theorem 7.6 on full subcategories of originally admitted objects -/
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
open CategoryTheory

/-- The inclusion of a support predicate reflects equality on objects and maps. -/
theorem supportFunctor_ext {C D : Type*} [Category* C] [Category* D]
    (P : ObjectProperty D) {F G : C ⥤ P.FullSubcategory}
    (same : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  refine CategoryTheory.Functor.ext (fun X => ObjectProperty.FullSubcategory.ext (Functor.congr_obj same X)) ?_
  intro X Y f
  apply P.ι.map_injective
  simpa only [Functor.map_comp, eqToHom_map] using Functor.congr_hom same f

/-- The comparison lifted through a support inclusion is the equality
comparison when both supported routes agree. -/
theorem preimage_eqToIso {C D : Type*} [Category* C] [Category* D]
    (P : ObjectProperty D) {F G : C ⥤ P.FullSubcategory} (h : F = G) :
    (P.fullyFaithfulι.whiskeringRight C).preimageIso
      (eqToIso (congrArg (fun L => L ⋙ P.ι) h)) = eqToIso h := by
  subst G
  exact Iso.ext ((P.fullyFaithfulι.whiskeringRight C).preimage_id (X := F))

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
