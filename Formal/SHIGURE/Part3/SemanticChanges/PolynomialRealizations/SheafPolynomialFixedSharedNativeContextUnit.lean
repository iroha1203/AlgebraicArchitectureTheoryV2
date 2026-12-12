import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionTyped
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextUnitComponents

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

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- Read the restricted coefficient unit by applying the strong context
transformation to the original vertical unit. -/
private theorem readContextUnit {S : Scheme.{u}}
    (A : TotalCategory (chosenModels D V.ctx S).toPseudoFunctor') :
    type_of% (map_verticalComparison (F := chosenModels D V.ctx S) (G := chosenModels D U.ctx S)
      ((chosenContextFamily D S).map (homOfLE inside.choose).op.toLoc) A.base
      (originalUnitComponent D V.ctx S A)) :=
  map_verticalComparison (F := chosenModels D V.ctx S) (G := chosenModels D U.ctx S)
    ((chosenContextFamily D S).map (homOfLE inside.choose).op.toLoc) A.base
    (originalUnitComponent D V.ctx S A)

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- The original vertical unit retains the same module-map components
under the whole supported declaration restriction (Theorem 7.6). -/
theorem totalCoefficientContext_unit (S : Scheme.{u})
    (A : TotalCategory (chosenModels D V.ctx S).toPseudoFunctor') :
    type_of% (verticalUnitSquare (chosenModels D U.ctx S) A.base
      (totalCoefficientContext_component D inside (𝟙 S) A) (readContextUnit D inside A)
      (originalUnitComponent D U.ctx S
        ((namedTotalRestriction D inside S).obj A))
      (originalUnitFiber (inside.choose A.base) S A.fiber)) :=
  verticalUnitSquare (chosenModels D U.ctx S) A.base
    (totalCoefficientContext_component D inside (𝟙 S) A) (readContextUnit D inside A)
    (originalUnitComponent D U.ctx S
      ((namedTotalRestriction D inside S).obj A))
    (originalUnitFiber (inside.choose A.base) S A.fiber)

end SHIGURE.PolynomialRealizations.FixedShared
