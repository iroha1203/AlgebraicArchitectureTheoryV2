import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedDatumCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTransportUnit

/-! # The native unit in the strict rooted total fiber -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open NativeFixedReduct
open NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

/-- Reading the fixed unit in the original category gives the refix inverse
followed by the native total unit. -/
def rootedCoefficientTotalUnitInclusion (S : Over X) :
    rootedCoefficientTotal data D U (𝟙 S) ⋙ Functor.Fiber.fiberInclusion ≅
      Functor.Fiber.fiberInclusion (p := totalReduct D U S.left) (S := rootedData data S) :=
  (rootedCoefficientTotalInclusion data D U (𝟙 S)).symm ≪≫
    Functor.isoWhiskerLeft Functor.Fiber.fiberInclusion (totalCoefficientUnit D U.ctx S.left)

/-- The native unit lifts into the original strict rooted fiber and is
natural for all whole total arrows. -/
def rootedCoefficientTotalUnit (S : Over X) :
    rootedCoefficientTotal data D U (𝟙 S) ≅ 𝟭 (FixedTotal D U (rootedData data S)) :=
  transportRefixUnit (totalReduct D U S.left)
    (totalCoefficientChange D U.ctx (𝟙 S.left)) (SharedModels.pullback (𝟙 S.left))
    (totalReduct_coefficient D U (𝟙 S.left)) (rootedData data S) (rootedDataMap data (𝟙 S))
    (rebaseTotalPoint D U (rootedDataMap data (𝟙 S))) (totalCoefficientUnit D U.ctx S.left)
    ((SharedModels.pullbackId S.left).app (rootedData data S)) (rootedDataMap_id data S)
    (coefficientTotal_unit_square D U (rootedData data S))

/-- Reading the unit after the actual refix recovers the native total unit. -/
theorem rootedCoefficientTotalUnit_square (S : Over X)
    (A : FixedTotal D U (rootedData data S)) :
    (rootedCoefficientTotalInclusion data D U (𝟙 S)).hom.app A ≫
        ((rootedCoefficientTotalUnit data D U S).hom.app A).val =
      (totalCoefficientUnit D U.ctx S.left).hom.app A.val :=
  transportRefixUnit_readout (totalReduct D U S.left)
    (totalCoefficientChange D U.ctx (𝟙 S.left)) (SharedModels.pullback (𝟙 S.left))
    (totalReduct_coefficient D U (𝟙 S.left)) (rootedData data S) (rootedDataMap data (𝟙 S))
    (rebaseTotalPoint D U (rootedDataMap data (𝟙 S))) (totalCoefficientUnit D U.ctx S.left)
    ((SharedModels.pullbackId S.left).app (rootedData data S)) (rootedDataMap_id data S)
    (coefficientTotal_unit_square D U (rootedData data S)) A

end SHIGURE.PolynomialRealizations.FixedShared
