import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientTowerReadout

/-! # The fixed inclusions preserve the coefficients of the original models -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

open CategoryTheory.Functor.Fiber

/-- For Construction 7.4 the actual inclusion reads the fixed unit as
the original unit. This is the same unit law as in Theorem 7.6. -/
theorem rootedInclusionUnit (S : Over X) :
    ContextUnitLaw fiberInclusion (F := rootedCoefficientTotal data D U (𝟙 S))
      (G := totalCoefficientChange D U.ctx (𝟙 S.left))
      (rootedCoefficientTotalInclusion data D U (𝟙 S))
      (rootedCoefficientTotalUnit data D U S) (totalCoefficientUnit D U.ctx S.left) :=
  rootedCoefficientTotalUnit_square data D U S

/-- For Construction 7.4 the two actual refixes and the direct refix
satisfy the same tower law as the restriction in Theorem 7.6. -/
theorem rootedInclusionTower {S T W : Over X} (f : T ⟶ S) (g : W ⟶ T) :
    ContextTowerLaw fiberInclusion fiberInclusion fiberInclusion
      (F := rootedCoefficientTotal data D U f) (G := rootedCoefficientTotal data D U g)
      (K := rootedCoefficientTotal data D U (g ≫ f))
      (F' := totalCoefficientChange D U.ctx f.left) (G' := totalCoefficientChange D U.ctx g.left)
      (K' := totalCoefficientChange D U.ctx (g ≫ f).left)
      (rootedCoefficientTotalInclusion data D U f) (rootedCoefficientTotalInclusion data D U g)
      (rootedCoefficientTotalInclusion data D U (g ≫ f))
      (rootedCoefficientTotalTower data D U f g) (totalCoefficientTower D U.ctx f.left g.left) := by
  intro M
  exact (rootedCoefficientTotalTower_square_expanded data D U f g M).symm.trans
    (Category.assoc _ _ _)

end SHIGURE.PolynomialRealizations.FixedShared
