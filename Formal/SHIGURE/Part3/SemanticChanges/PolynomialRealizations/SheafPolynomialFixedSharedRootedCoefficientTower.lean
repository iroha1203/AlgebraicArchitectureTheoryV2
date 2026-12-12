import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientTowerComponent

/-! # Natural scheme coefficient comparison in the strict rooted total fiber -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

/-- The iterated refix compares the entire native and fixed coefficient
functors over two composed scheme arrows. -/
def rootedCoefficientTotalIteratedInclusion {S T V : Over X} (f : T ⟶ S) (g : V ⟶ T) :
    Functor.Fiber.fiberInclusion ⋙
        (totalCoefficientChange D U.ctx f.left ⋙ totalCoefficientChange D U.ctx g.left) ≅
      (rootedCoefficientTotal data D U f ⋙ rootedCoefficientTotal data D U g) ⋙
        Functor.Fiber.fiberInclusion :=
  composeFixedInclusions (rootedCoefficientTotalInclusion data D U f)
    (rootedCoefficientTotalInclusion data D U g)

/-- The rooted compositor matches the original native compositor with the
actual refix on the direct coefficient image. -/
theorem rootedCoefficientTotalTower_square {S T V : Over X} (f : T ⟶ S) (g : V ⟶ T)
    (A : FixedTotal D U (rootedData data S)) :
    (rootedCoefficientTotalIteratedInclusion data D U f g).hom.app A ≫
        ((rootedCoefficientTotalTower data D U f g).hom.app A).val =
      (totalCoefficientTower D U.ctx f.left g.left).hom.app A.val ≫
        (rootedCoefficientTotalInclusion data D U (g ≫ f)).hom.app A :=
  transportRefixTower_readout (totalReduct D U S.left) (totalReduct D U T.left) (totalReduct D U V.left)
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
    (rootedDataMap_comp data f g) (coefficientTotal_tower_square D U f.left g.left (rootedData data S)) A

/-- Transport between equal over-arrows commutes with the actual refix. -/
theorem rootedCoefficientTotalInclusion_cast {S T : Over X} {f g : T ⟶ S} (same : f = g)
    (A : FixedTotal D U (rootedData data S)) :
    (rootedCoefficientTotalInclusion data D U f).hom.app A ≫
        (eqToHom (congrArg (fun a : T ⟶ S => (rootedCoefficientTotal data D U a).obj A) same)).val =
      eqToHom (congrArg (fun a : T ⟶ S => (totalCoefficientChange D U.ctx a.left).obj A.val) same) ≫
        (rootedCoefficientTotalInclusion data D U g).hom.app A := by
  cases same
  simp only [eqToHom_refl, Category.id_comp]
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

end SHIGURE.PolynomialRealizations.FixedShared
