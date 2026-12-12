import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextUnit

/-! # Native polynomial context tower on complete total categories -/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- A compositor rectangle of original fiber arrows gives the same
rectangle of their original whole vertical arrows. -/
theorem verticalTowerSquare {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (i : J) {A B C D E : F.obj (op i)}
    {a : (⟨i, A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, B⟩}
    {b : (⟨i, B⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, E⟩}
    {c : (⟨i, A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, C⟩}
    {d : (⟨i, C⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, D⟩}
    {e : (⟨i, D⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, E⟩}
    {a' : A ⟶ B} {b' : B ⟶ E} {c' : A ⟶ C} {d' : C ⟶ D} {e' : D ⟶ E}
    (left₁ : a = verticalArrow F i a') (left₂ : b = verticalArrow F i b')
    (right₁ : c = verticalArrow F i c') (right₂ : d = verticalArrow F i d')
    (right₃ : e = verticalArrow F i e') (square : a' ≫ b' = c' ≫ d' ≫ e') :
    a ≫ b = c ≫ d ≫ e := by
  rw [left₁, left₂, right₁, right₂, right₃, verticalArrow_comp, verticalArrow_comp,
    verticalArrow_comp, square]

/-- The forward compositor uses the original module compositor at every retained sort. -/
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
on its actual locally free models. -/
theorem originalTowerComponent (C : D.ClosedContextFamily) {S T W : Scheme.{u}}
    (f : T ⟶ S) (g : W ⟶ T)
    (A : TotalCategory (chosenModels D C S).toPseudoFunctor') :
    (totalCoefficientTower D C f g).hom.app A =
      verticalArrow (chosenModels D C W) A.base
        ((pullbackComp (T := DeclarationContext.Selected.theory (C.val A.base)) f g).hom.app A.fiber) :=
  totalCoefficientTower_component D C f g A

end SHIGURE.PolynomialRealizations.FixedShared
