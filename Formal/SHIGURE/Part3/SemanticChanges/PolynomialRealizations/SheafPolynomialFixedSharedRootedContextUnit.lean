import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedInclusionLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransportUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextRowUnit

/-! # Restriction preserves the unit for the prescribed data -/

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

/-- Theorem 7.6. The coefficient units of Construction 7.4 satisfy
the same law after the supported restriction of Construction 7.5. -/
theorem rootedCoefficientContext_unit (S : Over X) :
    ContextUnitLaw (restrictTotal D (data := rootedData data S) inside)
      (rootedContextComparison data D inside (𝟙 S))
      (rootedCoefficientTotalUnit data D V S) (rootedCoefficientTotalUnit data D U S) :=
  mixedTransportUnit (totalReduct D V S.left) (totalReduct D U S.left)
    (namedTotalRestriction D inside S.left) (namedRestrictionReduct D inside S.left)
    (rootedData data S)
    (totalCoefficientChange D V.ctx (𝟙 S.left)) (totalCoefficientChange D U.ctx (𝟙 S.left))
    (eqToIso (namedRestrictionCoefficient D inside (𝟙 S.left)))
    (totalCoefficientUnit D V.ctx S.left) (totalCoefficientUnit D U.ctx S.left)
    (rootedCoefficientTotal data D V (𝟙 S)) (rootedCoefficientTotal data D U (𝟙 S))
    (rootedCoefficientTotalInclusion data D V (𝟙 S)) (rootedCoefficientTotalInclusion data D U (𝟙 S))
    (rootedContextComparison data D inside (𝟙 S))
    (rootedCoefficientTotalUnit data D V S) (rootedCoefficientTotalUnit data D U S)
    (rootedCoefficientContext_square data D inside (𝟙 S))
    (rootedInclusionUnit data D V S) (rootedInclusionUnit data D U S)
    (contextRowUnit D inside S.left)

end SHIGURE.PolynomialRealizations.FixedShared
