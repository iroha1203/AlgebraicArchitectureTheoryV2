import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedDatumCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTransportTower

/-! # The native compositor component in the strict rooted total fiber -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct
open NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

/-- The natural compositor inside the strict rooted fiber reads the native
whole compositor through the actual refix at each original model. -/
def rootedCoefficientTotalTower {S T V : Over X} (f : T ⟶ S) (g : V ⟶ T) :
    rootedCoefficientTotal data D U f ⋙ rootedCoefficientTotal data D U g ≅
      rootedCoefficientTotal data D U (g ≫ f) :=
  transportRefixTower (totalReduct D U S.left) (totalReduct D U T.left) (totalReduct D U V.left)
    (totalCoefficientChange D U.ctx f.left) (totalCoefficientChange D U.ctx g.left)
    (totalCoefficientChange D U.ctx (g ≫ f).left)
    (SharedModels.pullback f.left) (SharedModels.pullback g.left) (SharedModels.pullback (g ≫ f).left)
    (totalReduct_coefficient D U f.left) (totalReduct_coefficient D U g.left)
    (totalReduct_coefficient D U (g ≫ f).left)
    (rootedData data S) (rootedData data T) (rootedData data V)
    (rootedDataMap data f) (rootedDataMap data g) (rootedDataMap data (g ≫ f))
    (rebaseTotalPoint D U (rootedDataMap data f))
    (rebaseTotalPoint D U (rootedDataMap data g))
    (rebaseTotalPoint D U (rootedDataMap data (g ≫ f)))
    (totalCoefficientTower D U.ctx f.left g.left)
    ((SharedModels.pullbackComp f.left g.left).app (rootedData data S))
    (rootedDataMap_comp data f g) (coefficientTotal_tower_square D U f.left g.left (rootedData data S))

end SHIGURE.PolynomialRealizations.FixedShared
