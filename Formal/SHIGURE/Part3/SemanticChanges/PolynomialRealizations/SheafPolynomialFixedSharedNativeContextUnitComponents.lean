import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextComponents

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

/-- Read a vertical comparison after applying a strong row map. This applies
to the coefficient unit and compositor and to the context comparison. -/
theorem map_verticalComparison {J : Type j} [Category.{h} J]
    {F G : Jᵒᵖ ⥤ Cat.{v,u}} (α : F.toPseudoFunctor' ⟶ G.toPseudoFunctor')
    (i : J) {A B : F.obj (op i)}
    {a : (⟨i, A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, B⟩} {H : A ⟶ B}
    (read : a = verticalArrow F i H) :
    (CoGrothendieck.map α).map a =
      verticalArrow G i ((α.app ⟨op i⟩).toFunctor.map H) := by
  rw [read]
  exact map_verticalArrow (F := F) (G := G) α i H

/-- A unit rectangle of the original models gives the same rectangle on
their original vertical total arrows. -/
theorem verticalUnitSquare {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (i : J) {A B C : F.obj (op i)}
    {a : (⟨i, A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, B⟩}
    {b : (⟨i, B⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, C⟩}
    {c : (⟨i, A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i, C⟩}
    {a' : A ⟶ B} {b' : B ⟶ C} {c' : A ⟶ C}
    (h₁ : a = verticalArrow F i a') (h₂ : b = verticalArrow F i b')
    (h₃ : c = verticalArrow F i c') (square : a' ≫ b' = c') : a ≫ b = c := by
  rw [h₁, h₂, h₃, verticalArrow_comp, square]

/-- The unit uses the original module unit at every retained sort. -/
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
original model category before applying the context transformation. -/
theorem originalUnitComponent (C : D.ClosedContextFamily) (S : Scheme.{u})
    (A : TotalCategory (chosenModels D C S).toPseudoFunctor') :
    (totalCoefficientUnit D C S).hom.app A =
      verticalArrow (chosenModels D C S) A.base
        ((pullbackId (T := DeclarationContext.Selected.theory (C.val A.base)) S).hom.app A.fiber) :=
  totalCoefficientUnit_component D C A

end SHIGURE.PolynomialRealizations.FixedShared
