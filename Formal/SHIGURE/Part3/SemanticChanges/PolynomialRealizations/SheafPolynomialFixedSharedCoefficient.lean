import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedChangeTransportReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTotal

/-! # Scheme pullback of whole polynomial changes with fixed shared structure

The existing chosen coefficient action and the rank-unlabelled shared model
pullback form a strict reduct square. The induced fiber functor acts on
arbitrary original state maps and on all comparisons between them.
-/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- A functor acts on the entire ordinary total reduct by changing the constant row. -/
private theorem ordinaryTotalReduct_postcompose {J : Type j} [Category.{h} J]
    {F : Jᵒᵖ ⥤ Cat.{u,u+1}} {C E : Type (u+1)} [Category.{u} C] [Category.{u} E]
    (α : F ⟶ (Functor.const Jᵒᵖ).obj (Cat.of C)) (M : C ⥤ E) :
    ordinaryTotalReduct F C α ⋙ M =
      ordinaryTotalReduct F E (α ≫ (Functor.const Jᵒᵖ).map M.toCatHom) := by
  let β := (Functor.const Jᵒᵖ).map M.toCatHom
  change ordinaryTotalReduct F C α ⋙ M = ordinaryTotalReduct F E (α ≫ β)
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B H
  simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [ordinary_total_reduct_map F C α, ordinary_total_reduct_map F E (α ≫ β)]
  simp only [eqToIso.hom, Cat.eqToHom_app]
  change M.map ((α.app (op A.base)).toFunctor.map H.fiber ≫ eqToHom _) =
    M.map ((α.app (op A.base)).toFunctor.map H.fiber) ≫ eqToHom _
  rw [Functor.map_comp, eqToHom_map]

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The ordinary row transformation formed using the existing strict scheme square. -/
def coefficientRow (U : D.ClosedContextFamily) (f : Y ⟶ X) :
    chosenModels D U X ⟶ chosenModels D U Y where
  app i := (schemeRows.coeff ((ContextFamilies.chosenTheory D U).op.obj i)).map f.op.toLoc
  naturality {_ _} a := schemeRows.square f.op ((ContextFamilies.chosenTheory D U).op.map a)

/-- The original chosen coefficient action on the entire native total category. -/
def totalCoefficientChange (U : D.ClosedContextFamily) (f : Y ⟶ X) :
    TotalCategory (chosenModels D U X).toPseudoFunctor' ⥤
      TotalCategory (chosenModels D U Y).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map ((chosenCoefficientFamily D U).map f.op.toLoc)

/-- The existing whole total action is the promotion of the same ordinary row map. -/
theorem totalCoefficientChange_eq (U : D.ClosedContextFamily) (f : Y ⟶ X) :
    totalCoefficientChange D U f =
      Pseudofunctor.CoGrothendieck.map (ordinaryChange (coefficientRow D U f)) := by
  have same := ordinary_row_coefficient_change
    (schemeRows.reindex (ContextFamilies.chosenTheory D U).op) f.op
  exact congrArg (fun a => Pseudofunctor.CoGrothendieck.map a) same.symm

/-- Pullback in the original total category and pulling back the whole shared data agree. -/
theorem totalReduct_coefficient (U : NamedContext D K) (f : Y ⟶ X) :
    totalReduct D U X ⋙ SharedModels.pullback f =
      totalCoefficientChange D U.ctx f ⋙ totalReduct D U Y := by
  have square : reductTransformation D U X ≫
      (Functor.const Jᵒᵖ).map (SharedModels.pullback (K := K) f).toCatHom =
      coefficientRow D U.ctx f ≫ reductTransformation D U Y := by
    apply NatTrans.ext
    funext i
    apply Cat.ext
    exact namedCoefficientSquare (T := (ContextFamilies.chosenTheory D U.ctx).obj i.unop)
      (U.names i.unop).val f
  rw [totalCoefficientChange_eq]
  unfold totalReduct
  rw [ordinaryTotalReduct_postcompose, ordinaryTotalReduct_precompose, square]

/-- Arbitrary scheme pullback on the original strict fixed total fiber. -/
def coefficientTotal (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K) :
    FixedTotal D U data ⥤ FixedTotal D U ((SharedModels.pullback f).obj data) :=
  transport (totalReduct D U X) (totalReduct D U Y) (totalCoefficientChange D U.ctx f)
    (SharedModels.pullback f) (totalReduct_coefficient D U f) data

/-- Forget the strict fiber condition after the original scheme pullback. -/
theorem coefficientTotal_forget_eq (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K) :
    type_of% (transport_forget (totalReduct D U X) (totalReduct D U Y) (totalCoefficientChange D U.ctx f)
    (SharedModels.pullback f) (totalReduct_coefficient D U f) data) :=
  transport_forget (totalReduct D U X) (totalReduct D U Y) (totalCoefficientChange D U.ctx f)
    (SharedModels.pullback f) (totalReduct_coefficient D U f) data

/-- The same coefficient action transports every original change and every endpoint comparison. -/
def coefficientChanges (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K) :
    ChangeGroupoid (FixedTotal D U data) ⥤
      ChangeGroupoid (FixedTotal D U ((SharedModels.pullback f).obj data)) :=
  mapChanges (coefficientTotal D U f data)

/-- Inclusion after coefficient transport reads the original ambient functor on changes and all comparison maps. -/
def coefficientChangesForgetIso (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K) :=
  transportChanges_forget (totalReduct D U X) (totalReduct D U Y) (totalCoefficientChange D U.ctx f)
    (SharedModels.pullback f) (totalReduct_coefficient D U f) data

end SHIGURE.PolynomialRealizations.FixedShared
