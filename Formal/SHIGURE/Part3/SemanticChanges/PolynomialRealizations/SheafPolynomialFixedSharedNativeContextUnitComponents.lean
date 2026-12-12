import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextVertical

/-! # Native polynomial context unit on complete total categories

For Theorem 7.6, the unit rectangle is checked on all retained sorts, then
transported to the original total category by the vertical inclusion.
-/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The unit uses the original module unit at every retained sort.
Unit part of Theorem 7.6 in the polynomial mode of Setting 7.1. -/
theorem originalUnitFiber {P : PrimitivePresentation.{u}}
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    {U V : DeclarationContext P} (inside : U ≤ V) (S : Scheme.{u})
    (A : LocallyFreePolynomialModels S (DeclarationContext.Selected.theory V)) :
    eqToHom (Functor.congr_obj (contextRestriction_scheme_square inside (𝟙 S)) A) ≫
        (contextRestrictionFunctor inside).map ((pullbackId S).hom.app A) =
      (pullbackId S).hom.app ((contextRestrictionFunctor inside).obj A) := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [LocallyFreePolynomialModels.comp_onSort, LocallyFreePolynomialModels.eqToHom_onSort,
    contextRestrictionFunctor_map_onSort, pullbackId_hom_onSort, eqToHom_refl, Category.id_comp]
  rfl

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
/-- At a single theory index read the assembled coefficient unit in the
original model category before applying the context transformation.
Unit part of Theorem 7.6 in the polynomial mode of Setting 7.1. -/
theorem originalUnitComponent (C : D.ClosedContextFamily) (S : Scheme.{u})
    (A : TotalCategory (chosenModels D C S).toPseudoFunctor') :
    (totalCoefficientUnit D C S).hom.app A =
      verticalArrow (chosenModels D C S) A.base
        ((pullbackId (T := DeclarationContext.Selected.theory (C.val A.base)) S).hom.app A.fiber) :=
  totalCoefficientUnit_component D C A

end SHIGURE.PolynomialRealizations.FixedShared
