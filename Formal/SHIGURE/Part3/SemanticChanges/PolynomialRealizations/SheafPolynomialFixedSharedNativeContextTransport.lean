import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextTower

/-! # Native polynomial context tower on complete total categories -/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

local notation "coefficient[" C "," q "]" => totalCoefficientChange D (NamedContext.ctx C) q
omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- Context restriction of the original tower for readVerticalTower in Theorem 7.7. -/
theorem readRestrictedTower {S T W : Scheme.{u}} (f : T ⟶ S) (g : W ⟶ T)
    (A : TotalCategory (chosenModels D V.ctx S).toPseudoFunctor') :
    type_of% (map_verticalComparison
      (F := chosenModels D V.ctx W) (G := chosenModels D U.ctx W)
      ((chosenContextFamily D W).map (homOfLE inside.choose).op.toLoc) A.base
      (originalTowerComponent D V.ctx f g A)) :=
  map_verticalComparison (F := chosenModels D V.ctx W) (G := chosenModels D U.ctx W)
    ((chosenContextFamily D W).map (homOfLE inside.choose).op.toLoc) A.base
    (originalTowerComponent D V.ctx f g A)

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- Scheme pullback of the mixed square for readVerticalTower in Theorem 7.7. -/
theorem readPulledContextComparison {S T W : Scheme.{u}} (f : T ⟶ S) (g : W ⟶ T)
    (A : TotalCategory (chosenModels D V.ctx S).toPseudoFunctor') :
    type_of% (map_verticalComparison (F := chosenModels D U.ctx T) (G := chosenModels D U.ctx W)
      ((chosenCoefficientFamily D U.ctx).map g.op.toLoc) A.base
      (totalCoefficientContext_component D inside f A)) :=
  map_verticalComparison (F := chosenModels D U.ctx T) (G := chosenModels D U.ctx W)
    ((chosenCoefficientFamily D U.ctx).map g.op.toLoc) A.base
    (totalCoefficientContext_component D inside f A)

end SHIGURE.PolynomialRealizations.FixedShared
