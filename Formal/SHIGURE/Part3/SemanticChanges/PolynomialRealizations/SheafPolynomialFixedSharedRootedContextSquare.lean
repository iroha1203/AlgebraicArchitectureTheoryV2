import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextComparison
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransport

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

/-- Theorem 7.6. Under the inclusions of Construction 7.4 the actual
comparison reduces to the supported square on the original models. -/
theorem rootedCoefficientContext_square {S T : Over X} (f : T ⟶ S) :
    ContextInclusionLaw (totalReduct D V S.left) (totalReduct D U S.left)
      (totalReduct D V T.left) (totalReduct D U T.left)
      (namedTotalRestriction D inside S.left) (namedTotalRestriction D inside T.left)
      (namedRestrictionReduct D inside S.left) (namedRestrictionReduct D inside T.left)
      (rootedData data S) (rootedData data T)
      (totalCoefficientChange D V.ctx f.left) (totalCoefficientChange D U.ctx f.left)
      (eqToIso (namedRestrictionCoefficient D inside f.left))
      (rootedCoefficientTotal data D V f) (rootedCoefficientTotal data D U f)
      (rootedCoefficientTotalInclusion data D V f) (rootedCoefficientTotalInclusion data D U f)
      (rootedContextComparison data D inside f) :=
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
    (namedRestrictionCoefficient D inside f.left)

end SHIGURE.PolynomialRealizations.FixedShared
