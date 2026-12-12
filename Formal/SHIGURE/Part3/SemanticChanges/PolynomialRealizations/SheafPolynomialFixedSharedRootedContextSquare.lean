import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionTyped
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedPasting
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientUnit

/-! # The mixed square at the original rooted datum -/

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

variable {S T : Over X} (f : T ⟶ S)

/-- Theorem 7.6. Apply mixedTransport to the two total reducts of the
shared models and supported contexts of Setting 7.1 in the polynomial mode. -/
theorem rootedCoefficientContext_square (A : FixedTotal D V (rootedData data S)) :
    type_of% (mixedTransport (totalReduct D V S.left) (totalReduct D U S.left)
    (totalReduct D V T.left) (totalReduct D U T.left)
    (namedTotalRestriction D inside S.left) (namedTotalRestriction D inside T.left)
    (SharedModels.pullback f.left)
    (totalCoefficientChange D V.ctx f.left) (totalCoefficientChange D U.ctx f.left)
    (namedRestrictionReduct D inside S.left) (namedRestrictionReduct D inside T.left)
    (totalReduct_coefficient D V f.left) (totalReduct_coefficient D U f.left)
    (rootedData data S) (rootedDataMap data f)
    (rebaseTotalPoint D V (rootedDataMap data f)) (rebaseTotalPoint D U (rootedDataMap data f))
    (coefficientTotal_context D inside f.left (rootedData data S))
    (totalCoefficient_context D inside f.left) A) :=
  mixedTransport (totalReduct D V S.left) (totalReduct D U S.left)
    (totalReduct D V T.left) (totalReduct D U T.left)
    (namedTotalRestriction D inside S.left) (namedTotalRestriction D inside T.left)
    (SharedModels.pullback f.left)
    (totalCoefficientChange D V.ctx f.left) (totalCoefficientChange D U.ctx f.left)
    (namedRestrictionReduct D inside S.left) (namedRestrictionReduct D inside T.left)
    (totalReduct_coefficient D V f.left) (totalReduct_coefficient D U f.left)
    (rootedData data S) (rootedDataMap data f)
    (rebaseTotalPoint D V (rootedDataMap data f)) (rebaseTotalPoint D U (rootedDataMap data f))
    (coefficientTotal_context D inside f.left (rootedData data S))
    (totalCoefficient_context D inside f.left) A

end SHIGURE.PolynomialRealizations.FixedShared
