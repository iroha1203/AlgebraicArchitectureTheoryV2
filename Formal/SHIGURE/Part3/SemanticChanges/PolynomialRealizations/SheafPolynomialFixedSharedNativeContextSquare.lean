import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextTransport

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
/-- Lift the five original arrows before comparing their fiber composites in Theorem 7.7. -/
theorem readVerticalTower {S T W : Scheme.{u}} (f : T ⟶ S) (g : W ⟶ T)
    (A : TotalCategory (chosenModels D V.ctx S).toPseudoFunctor') :
    type_of% (verticalTowerSquare (chosenModels D U.ctx W) A.base
      (originalTowerComponent D U.ctx f g
        ⟨A.base, (contextRestrictionFunctor (X := S) (inside.choose A.base)).obj A.fiber⟩)
      (totalCoefficientContext_component D inside (g ≫ f) A)
      (readPulledContextComparison D inside f g A)
      (totalCoefficientContext_component D inside g (coefficient[V, f].obj A))
      (readRestrictedTower D inside f g A)) :=
  verticalTowerSquare (chosenModels D U.ctx W) A.base
    (originalTowerComponent D U.ctx f g
        ⟨A.base, (contextRestrictionFunctor (X := S) (inside.choose A.base)).obj A.fiber⟩)
    (totalCoefficientContext_component D inside (g ≫ f) A)
    (readPulledContextComparison D inside f g A)
    (totalCoefficientContext_component D inside g (coefficient[V, f].obj A))
    (readRestrictedTower D inside f g A)

end SHIGURE.PolynomialRealizations.FixedShared
