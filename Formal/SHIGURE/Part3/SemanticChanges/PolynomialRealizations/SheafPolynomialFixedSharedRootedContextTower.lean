import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransportTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextRowTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedInclusionLaws

/-! # Composition for supported restriction at the prescribed datum -/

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

/-- Theorem 7.6. Restriction along a supported inclusion of Construction 7.5
preserves the rooted coefficient compositor of the actual models of Setting 7.1. -/
theorem rootedCoefficientContext_tower {S T W : Over X} (f : T ⟶ S) (g : W ⟶ T) :
    ContextTowerLaw (restrictTotal D (data := rootedData data S) inside)
      (restrictTotal D (data := rootedData data T) inside)
      (restrictTotal D (data := rootedData data W) inside)
      (rootedContextComparison data D inside f) (rootedContextComparison data D inside g)
      (rootedContextComparison data D inside (g ≫ f))
      (rootedCoefficientTotalTower data D V f g) (rootedCoefficientTotalTower data D U f g) :=
  mixedTransportTower
    (totalReduct D V S.left) (totalReduct D U S.left)
    (totalReduct D V T.left) (totalReduct D U T.left)
    (totalReduct D V W.left) (totalReduct D U W.left)
    (namedTotalRestriction D inside S.left)
    (namedTotalRestriction D inside T.left)
    (namedTotalRestriction D inside W.left)
    (namedRestrictionReduct D inside S.left) (namedRestrictionReduct D inside T.left)
    (namedRestrictionReduct D inside W.left)
    (rootedData data S) (rootedData data T) (rootedData data W)
    (totalCoefficientChange D V.ctx f.left) (totalCoefficientChange D V.ctx g.left)
    (totalCoefficientChange D V.ctx (g ≫ f).left)
    (totalCoefficientChange D U.ctx f.left) (totalCoefficientChange D U.ctx g.left)
    (totalCoefficientChange D U.ctx (g ≫ f).left)
    (eqToIso (namedRestrictionCoefficient D inside f.left))
    (eqToIso (namedRestrictionCoefficient D inside g.left))
    (eqToIso (namedRestrictionCoefficient D inside (g ≫ f).left))
    (totalCoefficientTower D V.ctx f.left g.left) (totalCoefficientTower D U.ctx f.left g.left)
    (rootedCoefficientTotal data D V f) (rootedCoefficientTotal data D V g)
    (rootedCoefficientTotal data D V (g ≫ f))
    (rootedCoefficientTotal data D U f) (rootedCoefficientTotal data D U g)
    (rootedCoefficientTotal data D U (g ≫ f))
    (rootedCoefficientTotalInclusion data D V f) (rootedCoefficientTotalInclusion data D V g)
    (rootedCoefficientTotalInclusion data D V (g ≫ f))
    (rootedCoefficientTotalInclusion data D U f) (rootedCoefficientTotalInclusion data D U g)
    (rootedCoefficientTotalInclusion data D U (g ≫ f))
    (rootedContextComparison data D inside f) (rootedContextComparison data D inside g)
    (rootedContextComparison data D inside (g ≫ f))
    (rootedCoefficientTotalTower data D V f g) (rootedCoefficientTotalTower data D U f g)
    (rootedCoefficientContext_square data D inside f)
    (rootedCoefficientContext_square data D inside g)
    (rootedCoefficientContext_square data D inside (g ≫ f))
    (rootedInclusionTower data D V f g)
    (rootedInclusionTower data D U f g)
    (contextRowTower D inside f.left g.left)

end SHIGURE.PolynomialRealizations.FixedShared
