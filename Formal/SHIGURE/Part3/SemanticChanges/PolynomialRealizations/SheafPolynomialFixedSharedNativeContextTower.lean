import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextVertical

/-! # Native polynomial context tower on complete total categories -/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The forward compositor uses the original module compositor at every retained sort.
Tower part of Theorem 7.6 in the polynomial mode of Setting 7.1. -/
theorem originalTowerFiber {P : PrimitivePresentation.{u}}
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    {U V : DeclarationContext P} (inside : U ≤ V) {S T W : Scheme.{u}}
    (f : T ⟶ S) (g : W ⟶ T) (A : LocallyFreePolynomialModels S (DeclarationContext.Selected.theory V)) :
    (pullbackComp f g).hom.app ((contextRestrictionFunctor inside).obj A) ≫
        eqToHom (Functor.congr_obj (contextRestriction_scheme_square inside (g ≫ f)) A) =
      (pullbackFunctor g).map (eqToHom (Functor.congr_obj (contextRestriction_scheme_square inside f) A)) ≫
        eqToHom (Functor.congr_obj (contextRestriction_scheme_square inside g) ((pullbackFunctor f).obj A)) ≫
        (contextRestrictionFunctor inside).map ((pullbackComp f g).hom.app A) := by
  rw [eqToHom_map]
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [LocallyFreePolynomialModels.comp_onSort, LocallyFreePolynomialModels.eqToHom_onSort,
    contextRestrictionFunctor_map_onSort, pullbackComp_hom_onSort, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The two-step coefficient comparison over one theory index is the one
on its actual locally free models.
Tower part of Theorem 7.6 in the polynomial mode of Setting 7.1. -/
theorem originalTowerComponent (C : D.ClosedContextFamily) {S T W : Scheme.{u}}
    (f : T ⟶ S) (g : W ⟶ T)
    (A : TotalCategory (chosenModels D C S).toPseudoFunctor') :
    (totalCoefficientTower D C f g).hom.app A =
      verticalArrow (chosenModels D C W) A.base
        ((pullbackComp (T := DeclarationContext.Selected.theory (C.val A.base)) f g).hom.app A.fiber) :=
  totalCoefficientTower_component D C f g A

end SHIGURE.PolynomialRealizations.FixedShared
