import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionIdRoutes
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionReadout

/-! # Identity of supported restriction on the rooted mixed comparison

## Implementation notes

The statement uses type_of% to specialize the generic comparison before
unfolding the total categories. Its ingredients are the actual coefficient
functors, rebaseTotalPoint and the context square defining rootedCoefficientContextIso.
This keeps the transport equalities in the formula from Theorem 7.7.
-/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {S T : Over X} (f : T ⟶ S)

/-- For the identity context inclusion, the rooted mixed comparison
takes the target context unit to the coefficient image of the source unit.
Theorem 7.6, specializing restrictionIdRoutes to the polynomial mode
of Setting 7.1 with shared data and only total operations. -/
theorem rootedCoefficientContext_restrictId (U : NamedContext D K)
    (A : FixedTotal D U (rootedData data S)) :
    type_of% (restrictionIdRoutes (totalReduct D U T.left)
    (polynomialChosenModeContextChange D (le_refl U.ctx) T.left)
    (total_reduct_context D (le_refl U) T.left) (rootedDataMap data f)
    (rebaseTotalPoint D U (rootedDataMap data f))
    (restrictTotal D (data := rootedData data S) (le_refl U))
    (coefficientTotal D U f.left (rootedData data S))
    (coefficientTotal_context D (le_refl U) f.left (rootedData data S))
    (restrictTotal_id D U (rootedData data S)) (restrictTotal_id D U (rootedData data T))
    (totalContext_id D U.ctx T.left) A) :=
  restrictionIdRoutes (totalReduct D U T.left)
    (polynomialChosenModeContextChange D (le_refl U.ctx) T.left)
    (total_reduct_context D (le_refl U) T.left) (rootedDataMap data f)
    (rebaseTotalPoint D U (rootedDataMap data f))
    (restrictTotal D (data := rootedData data S) (le_refl U))
    (coefficientTotal D U f.left (rootedData data S))
    (coefficientTotal_context D (le_refl U) f.left (rootedData data S))
    (restrictTotal_id D U (rootedData data S)) (restrictTotal_id D U (rootedData data T))
    (totalContext_id D U.ctx T.left) A

end SHIGURE.PolynomialRealizations.FixedShared
