import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedHomEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCommaObjectEquivalence
import Mathlib.CategoryTheory.Equivalence

/-! # The actual mixed comparison is an equivalence of categories

Theorem 7.6 uses the already constructed comparison functor on all actual
mixed fixed models and all original comma squares.

## Implementation notes

The inverse uses the whole-object equivalence's inverse, rather than an
arbitrary essentially-surjective choice. A small abstract categorical
construction transports arrows along the object roundtrips, retaining exact
recovery of every original endpoint/arrow triple.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Abstract API supporting Theorem 7.6: transport a fully faithful functor's inverse maps along exact object recovery. -/
private def inverseFromObjectRoundtrip {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) (hF : F.FullyFaithful) (G : E → C)
    (ε : ∀ X, F.obj (G X) = X) : E ⥤ C where
  obj := G
  map {X Y} m := hF.preimage (eqToHom (ε X) ≫ m ≫ eqToHom (ε Y).symm)
  map_id X := by
    apply hF.map_injective
    simp only [hF.map_preimage, F.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp m n := by
    apply hF.map_injective
    simp only [hF.map_preimage, F.map_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

/-- Abstract API supporting Theorem 7.6: full faithfulness and exact object roundtrips produce an equivalence with the given inverse objects. -/
private def equivalenceFromObjectRoundtrips {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) (hF : F.FullyFaithful) (G : E → C)
    (η : ∀ X, G (F.obj X) = X) (ε : ∀ X, F.obj (G X) = X) : C ≌ E where
  functor := F
  inverse := inverseFromObjectRoundtrip F hF G ε
  unitIso := NatIso.ofComponents (fun X => eqToIso (η X).symm) (fun m => by
    apply hF.map_injective
    change F.map (m ≫ eqToHom (η _).symm) =
      F.map (eqToHom (η _).symm ≫ hF.preimage
        (eqToHom (ε _) ≫ F.map m ≫ eqToHom (ε _).symm))
    simp only [F.map_comp, eqToHom_map, hF.map_preimage,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  counitIso := NatIso.ofComponents (fun X => eqToIso (ε X)) (fun m => by
    change F.map (hF.preimage (eqToHom (ε _) ≫ m ≫ eqToHom (ε _).symm)) ≫
      eqToHom (ε _) = eqToHom (ε _) ≫ m
    simp only [hF.map_preimage, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id])
  functor_unitIso_comp X := by
    change F.map (eqToHom (η X).symm) ≫ eqToHom (ε (F.obj X)) = 𝟙 (F.obj X)
    simp only [eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- Comparison API: the actual inverse hom maps provide mathlib's full-faithfulness data without choosing arrows. -/
def comparisonFullyFaithful (f : P ⟶ Q) (D : Structure K) :
    (comparisonFunctor f D).FullyFaithful where
  preimage := assembleCommaHom f D
  map_preimage := comparisonFunctor_map_assembleCommaHom f D
  preimage_map := assembleCommaHom_comparisonFunctor_map f D

/-- Theorem 7.6: the original comparison functor is an actual categorical equivalence on all mixed fixed models. -/
def comparisonCategoryEquivalence (f : P ⟶ Q) (D : Structure K) :
    ComparisonFixedModel f D ≌ Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f) :=
  equivalenceFromObjectRoundtrips (comparisonFunctor f D) (comparisonFullyFaithful f D)
    (comparisonCommaObjectEquiv f D).symm
    (comparisonCommaObjectEquiv_left_inverse f D)
    (comparisonCommaObjectEquiv_right_inverse f D)

/-- Category-equivalence API: its whole forward functor is the original comparison functor. -/
theorem comparisonCategoryEquivalence_functor (f : P ⟶ Q) (D : Structure K) :
    (comparisonCategoryEquivalence f D).functor = comparisonFunctor f D := rfl

/-- Category-equivalence API: every original mixed object has exactly its original comma image. -/
theorem comparisonCategoryEquivalence_obj (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (comparisonCategoryEquivalence f D).functor.obj C = (comparisonFunctor f D).obj C := rfl

/-- Category-equivalence API: every original mixed arrow has exactly its original whole semantic square. -/
theorem comparisonCategoryEquivalence_map (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : FixedModel.Hom C C') :
    (comparisonCategoryEquivalence f D).functor.map g = (comparisonFunctor f D).map g := rfl

/-- Category-equivalence API: inverse objects are the exact whole mixed models assembled from the original comma data. -/
theorem comparisonCategoryEquivalence_inverse_obj (f : P ⟶ Q) (D : Structure K)
    (X : Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f)) :
    (comparisonCategoryEquivalence f D).inverse.obj X = (comparisonCommaObjectEquiv f D).symm X := rfl

/-- Category-equivalence API: each original comma arrow is assembled after transport along the exact whole-object roundtrips. -/
theorem comparisonCategoryEquivalence_inverse_map (f : P ⟶ Q) (D : Structure K)
    {X Y : Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f)} (m : X ⟶ Y) :
    (comparisonCategoryEquivalence f D).inverse.map m =
      assembleCommaHom f D
        (eqToHom (comparisonCommaObjectEquiv_right_inverse f D X) ≫ m ≫
          eqToHom (comparisonCommaObjectEquiv_right_inverse f D Y).symm) := rfl

/-- Category-equivalence API: the inverse preserves the whole independently supplied source, target, and semantic arrow triple. -/
theorem comparisonCategoryEquivalence_inverse_semanticData (f : P ⟶ Q) (D : Structure K)
    (X : Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f)) :
    comparisonSemanticDataEquiv f D ((comparisonCategoryEquivalence f D).inverse.obj X) =
      ⟨X.left, X.right, X.hom⟩ :=
  comparisonCommaObjectEquiv_symm_semanticData f D X

/-- Category-equivalence API: the forward/inverse roundtrip recovers every original comma object by whole equality. -/
theorem comparisonCategoryEquivalence_obj_inverse_obj (f : P ⟶ Q) (D : Structure K)
    (X : Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f)) :
    (comparisonCategoryEquivalence f D).functor.obj
      ((comparisonCategoryEquivalence f D).inverse.obj X) = X :=
  comparisonCommaObjectEquiv_right_inverse f D X

/-- Category-equivalence API: the inverse/forward roundtrip recovers every original mixed model by whole equality. -/
theorem comparisonCategoryEquivalence_inverse_obj_obj (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (comparisonCategoryEquivalence f D).inverse.obj
      ((comparisonCategoryEquivalence f D).functor.obj C) = C :=
  comparisonCommaObjectEquiv_left_inverse f D C

/-- Category-equivalence API: the original comparison functor is essentially surjective on all original comma objects. -/
instance comparisonFunctorEssSurj (f : P ⟶ Q) (D : Structure K) : (comparisonFunctor f D).EssSurj :=
  (comparisonFunctor f D).essSurj_of_surj (comparisonCommaObjectEquiv f D).surjective

/-- Category-equivalence API: full faithfulness and whole-object surjectivity give mathlib's equivalence predicate. -/
instance comparisonFunctorIsEquivalence (f : P ⟶ Q) (D : Structure K) :
    (comparisonFunctor f D).IsEquivalence where

end SHIGURE.SemanticChanges.LiteralMixed
