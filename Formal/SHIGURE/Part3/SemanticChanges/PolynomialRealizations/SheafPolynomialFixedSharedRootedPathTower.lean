import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths

/-! # The rooted coefficient tower after restriction on all primitive paths

## Implementation notes

The type of the generic path law keeps the actual rooted comparisons
and all their evaluation functors. Specialize it to the original edge
bijection at each corner before reducing any fixed category.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

/-- Theorem 7.7. The original restriction of Construction 7.5 preserves
the coefficient tower at every degree of the primitive path presentation. -/
theorem rootedPrimitivePath_tower {S T W : Over X} (f : T ⟶ S) (g : W ⟶ T) (n : ℕ) :
    type_of% (ContextTowerLaw.paths
      (primitiveArrowEquiv D V (rootedData data S)) (primitiveArrowEquiv D U (rootedData data S))
      (primitiveArrowEquiv D V (rootedData data T)) (primitiveArrowEquiv D U (rootedData data T))
      (primitiveArrowEquiv D V (rootedData data W)) (primitiveArrowEquiv D U (rootedData data W))
      (rootedCoefficientContext_tower data D inside f g) n) :=
  ContextTowerLaw.paths
    (primitiveArrowEquiv D V (rootedData data S)) (primitiveArrowEquiv D U (rootedData data S))
    (primitiveArrowEquiv D V (rootedData data T)) (primitiveArrowEquiv D U (rootedData data T))
    (primitiveArrowEquiv D V (rootedData data W)) (primitiveArrowEquiv D U (rootedData data W))
    (rootedCoefficientContext_tower data D inside f g) n

end SHIGURE.PolynomialRealizations.FixedShared
