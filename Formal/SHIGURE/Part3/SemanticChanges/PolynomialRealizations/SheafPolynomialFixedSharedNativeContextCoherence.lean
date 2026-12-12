import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextSquare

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

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- The original vertical tower retains every native module-map component
under both orders of the whole scheme and declaration transports. -/
theorem totalCoefficientContext_tower {S T W : Scheme.{u}} (f : T ⟶ S) (g : W ⟶ T)
    (A : TotalCategory (chosenModels D V.ctx S).toPseudoFunctor') :
    type_of% (readVerticalTower D inside f g A (originalTowerFiber (inside.choose A.base) f g A.fiber)) :=
  readVerticalTower D inside f g A (originalTowerFiber (inside.choose A.base) f g A.fiber)

end SHIGURE.PolynomialRealizations.FixedShared
