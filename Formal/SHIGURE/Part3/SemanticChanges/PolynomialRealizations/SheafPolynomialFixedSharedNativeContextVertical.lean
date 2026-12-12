import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextRoutes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientCoherence

/-! # Original vertical components of native polynomial context comparisons -/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- A strong row map carries an original vertical arrow by its actual component functor.
API for the row maps of Construction 7.5 in Theorem 7.6. -/
theorem map_verticalArrow {J : Type j} [Category.{h} J]
    {F G : Jᵒᵖ ⥤ Cat.{v,u}} (α : F.toPseudoFunctor' ⟶ G.toPseudoFunctor')
    (i : J) {A B : F.obj (op i)} (H : A ⟶ B) :
    (CoGrothendieck.map α).map (verticalArrow F i H) =
      verticalArrow G i ((α.app ⟨op i⟩).toFunctor.map H) := by
  let L := (α.app ⟨op i⟩).toFunctor
  let k := (α.naturality (𝟙 i).op.toLoc).hom.toNatTrans.app B
  let b := (F.toPseudoFunctor'.mapId ⟨op i⟩).inv.toNatTrans.app B
  let c := (G.toPseudoFunctor'.mapId ⟨op i⟩).inv.toNatTrans.app (L.obj B)
  have identity : L.map b ≫ k = c := by
    have read := CoGrothendieck.Hom.congr
      ((CoGrothendieck.map α).map_id (⟨i, B⟩ : TotalCategory F.toPseudoFunctor'))
    simpa only [eqToHom_refl, Category.comp_id] using read
  refine CoGrothendieck.Hom.ext _ _ ?_ ?_
  · rfl
  change L.map (H ≫ b) ≫ k = (L.map H ≫ c) ≫ 𝟙 _
  rw [Category.comp_id, Functor.map_comp, Category.assoc, identity]

/-- Composition of original vertical arrows is induced by composition in the same fiber.
API for the row maps of Construction 7.5 in Theorem 7.6. -/
theorem verticalArrow_comp {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (i : J) {A B C : F.obj (op i)} (H : A ⟶ B) (L : B ⟶ C) :
    verticalArrow F i H ≫ verticalArrow F i L = verticalArrow F i (H ≫ L) :=
  ((CoGrothendieck.ι F.toPseudoFunctor' i).map_comp H L).symm

/-- Transport of an equality between original fiber models gives the same
vertical arrow as transport of the equality of their original total models.
API for the row maps of Construction 7.5 in Theorem 7.6. -/
theorem verticalArrow_eqToHom {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (i : J) {A B : F.obj (op i)} (s : A = B) :
    verticalArrow F i (eqToHom s) =
      eqToHom (congrArg (fun A => (⟨i, A⟩ : TotalCategory F.toPseudoFunctor')) s) := by
  cases s
  simpa only [eqToHom_refl] using (CoGrothendieck.ι F.toPseudoFunctor' i).map_id A

end SHIGURE.PolynomialRealizations.FixedShared
