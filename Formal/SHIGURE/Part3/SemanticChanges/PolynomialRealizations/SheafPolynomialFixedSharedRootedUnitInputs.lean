import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedNativeUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextUnit

/-! # Supported context unit modification of the actual rooted polynomial comparison -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

/-- Theorem 7.6. Specialize the unit comparison before supplying
the two reduct squares of the models of Setting 7.1. -/
theorem rootedUnitInputs (S : Over X) :
    type_of% (mixedNativeUnit (totalReduct D V S.left) (totalReduct D U S.left)
    (namedTotalRestriction D inside S.left) (SharedModels.pullback (𝟙 S.left))
    (totalCoefficientChange D V.ctx (𝟙 S.left)) (totalCoefficientChange D U.ctx (𝟙 S.left))
    (namedRestrictionReduct D inside S.left) (totalReduct_coefficient D V (𝟙 S.left))
    (totalReduct_coefficient D U (𝟙 S.left)) (rootedData data S) (rootedDataMap data (𝟙 S))
    (rebaseTotalPoint D V (rootedDataMap data (𝟙 S))) (rebaseTotalPoint D U (rootedDataMap data (𝟙 S)))
    (coefficientTotal_context D inside (𝟙 S.left) (rootedData data S))
    (totalCoefficient_context D inside (𝟙 S.left))
    (totalCoefficientUnit D V.ctx S.left) (totalCoefficientUnit D U.ctx S.left)
    ((SharedModels.pullbackId S.left).app (rootedData data S)) (rootedDataMap_id data S)) :=
  mixedNativeUnit (totalReduct D V S.left) (totalReduct D U S.left)
    (namedTotalRestriction D inside S.left) (SharedModels.pullback (𝟙 S.left))
    (totalCoefficientChange D V.ctx (𝟙 S.left)) (totalCoefficientChange D U.ctx (𝟙 S.left))
    (namedRestrictionReduct D inside S.left) (totalReduct_coefficient D V (𝟙 S.left))
    (totalReduct_coefficient D U (𝟙 S.left)) (rootedData data S) (rootedDataMap data (𝟙 S))
    (rebaseTotalPoint D V (rootedDataMap data (𝟙 S))) (rebaseTotalPoint D U (rootedDataMap data (𝟙 S)))
    (coefficientTotal_context D inside (𝟙 S.left) (rootedData data S))
    (totalCoefficient_context D inside (𝟙 S.left))
    (totalCoefficientUnit D V.ctx S.left) (totalCoefficientUnit D U.ctx S.left)
    ((SharedModels.pullbackId S.left).app (rootedData data S)) (rootedDataMap_id data S)

end SHIGURE.PolynomialRealizations.FixedShared
