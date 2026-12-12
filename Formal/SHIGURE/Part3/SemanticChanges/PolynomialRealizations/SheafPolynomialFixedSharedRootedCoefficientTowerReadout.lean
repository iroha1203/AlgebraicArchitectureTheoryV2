import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientTower

/-! # Components of successive rooted refixes -/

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

/-- The two successive actual refixes read as the coefficient image of the
first refix followed by the second refix.
API for rootedCoefficientTotalTower in Construction 7.4. Setting 7.1 supplies
the shared data and context in the polynomial mode of total operations. -/
theorem rootedCoefficientTotalIteratedInclusion_hom_app {S T V : Over X}
    (f : T ⟶ S) (g : V ⟶ T) (A : FixedTotal D U (rootedData data S)) :
    (rootedCoefficientTotalIteratedInclusion data D U f g).hom.app A =
      (totalCoefficientChange D U.ctx g.left).map
        ((rootedCoefficientTotalInclusion data D U f).hom.app A) ≫
      (rootedCoefficientTotalInclusion data D U g).hom.app
        ((rootedCoefficientTotal data D U f).obj A) :=
  rfl

/-- The original tower square written with the two separate refix maps.
API for rootedCoefficientTotalTower in Construction 7.4. Setting 7.1 supplies
the shared data and context in the polynomial mode of total operations. -/
theorem rootedCoefficientTotalTower_square_expanded {S T V : Over X}
    (f : T ⟶ S) (g : V ⟶ T) (A : FixedTotal D U (rootedData data S)) :
    ((totalCoefficientChange D U.ctx g.left).map
        ((rootedCoefficientTotalInclusion data D U f).hom.app A) ≫
      (rootedCoefficientTotalInclusion data D U g).hom.app
        ((rootedCoefficientTotal data D U f).obj A)) ≫
      ((rootedCoefficientTotalTower data D U f g).hom.app A).val =
    (totalCoefficientTower D U.ctx f.left g.left).hom.app A.val ≫
      (rootedCoefficientTotalInclusion data D U (g ≫ f)).hom.app A :=
  (congrArg (fun a => a ≫ ((rootedCoefficientTotalTower data D U f g).hom.app A).val)
    (rootedCoefficientTotalIteratedInclusion_hom_app data D U f g A)).symm.trans
      (rootedCoefficientTotalTower_square data D U f g A)

/-- The native compositor is natural across the actual first refix.
API for rootedCoefficientTotalTower in Construction 7.4. Setting 7.1 supplies
the shared data and context in the polynomial mode of total operations. -/
theorem rootedCoefficientTotalTower_naturality_refix {S T V W : Over X}
    (f : T ⟶ S) (g : V ⟶ T) (h : W ⟶ V) (A : FixedTotal D U (rootedData data S)) :
    let B := (rootedCoefficientTotal data D U f).obj A
    let rf := (rootedCoefficientTotalInclusion data D U f).hom.app A
    let G := totalCoefficientChange D U.ctx g.left
    let H := totalCoefficientChange D U.ctx h.left
    let GH := totalCoefficientChange D U.ctx (h ≫ g).left
    let n := (totalCoefficientTower D U.ctx g.left h.left).hom
    H.map (G.map rf) ≫ n.app B.val =
      n.app ((totalCoefficientChange D U.ctx f.left).obj A.val) ≫ GH.map rf :=
  (totalCoefficientTower D U.ctx g.left h.left).hom.naturality
    ((rootedCoefficientTotalInclusion data D U f).hom.app A)

end SHIGURE.PolynomialRealizations.FixedShared
