import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientTowerReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTotalCoefficientNativeCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTransportTowerLaws

/-! # Unit coherence in the strict rooted total fiber -/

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

/-- The native triangle after reading the fixed coefficient arrows in the original category.
Triangle lemma for rootedCoefficientTotalPseudofunctor in Construction 7.4.
The fixed data of Setting 7.1 use the polynomial mode with only total operations. -/
private theorem rootedCoefficientTotalTower_leftUnit_val {S T : Over X} (f : T ⟶ S)
    (A : FixedTotal D U (rootedData data S)) :
    let α := Category.comp_id f
    let target := fun a : T ⟶ S => (rootedCoefficientTotal data D U a).obj A
    let t := (rootedCoefficientTotalTower data D U (𝟙 S) f).hom.app A
    let unit := (rootedCoefficientTotalUnit data D U S).hom.app A
    t.val ≫ (eqToHom (congrArg target α)).val =
      ((rootedCoefficientTotal data D U f).map unit).val := by
  dsimp only
  let I := (rootedCoefficientTotalIteratedInclusion data D U (𝟙 S) f).app A
  let α := Category.comp_id f
  let B := (rootedCoefficientTotal data D U (𝟙 S)).obj A
  let G := totalCoefficientChange D U.ctx f.left
  let r := rootedCoefficientTotalInclusion data D U f
  let rId := (rootedCoefficientTotalInclusion data D U (𝟙 S)).hom.app A
  let rComp := (rootedCoefficientTotalInclusion data D U (f ≫ 𝟙 S)).hom.app A
  let t := (rootedCoefficientTotalTower data D U (𝟙 S) f).hom.app A
  let c := eqToHom (congrArg (fun a : T ⟶ S => (rootedCoefficientTotal data D U a).obj A) α)
  let c₀ := eqToHom (congrArg (fun a : T ⟶ S =>
    (totalCoefficientChange D U.ctx a.left).obj A.val) α)
  let n := (totalCoefficientTower D U.ctx (𝟙 S.left) f.left).hom.app A.val
  let unit := (rootedCoefficientTotalUnit data D U S).hom.app A
  let nUnit := (totalCoefficientUnit D U.ctx S.left).hom.app A.val
  let u := ((rootedCoefficientTotal data D U f).map unit).val
  exact transportTower_leftUnit G rId unit.val nUnit (r.hom.app B) (r.hom.app A)
    I t.val c.val rComp n c₀ u
    (rootedCoefficientTotalIteratedInclusion_hom_app data D U (𝟙 S) f A)
    (rootedCoefficientTotalTower_square data D U (𝟙 S) f A)
    (rootedCoefficientTotalInclusion_cast data D U α A)
    (totalCoefficientTower_leftUnit D U.ctx f.left A.val)
    (rootedCoefficientTotalUnit_square data D U S A) (r.hom.naturality unit)

/-- A rooted tower beginning with identity is the rooted coefficient
image of the strict fixed unit.
Triangle lemma for rootedCoefficientTotalPseudofunctor in Construction 7.4.
The fixed data of Setting 7.1 use the polynomial mode with only total operations. -/
theorem rootedCoefficientTotalTower_leftUnit {S T : Over X} (f : T ⟶ S)
    (A : FixedTotal D U (rootedData data S)) :
    (rootedCoefficientTotalTower data D U (𝟙 S) f).hom.app A ≫
        eqToHom (congrArg (fun a : T ⟶ S => (rootedCoefficientTotal data D U a).obj A)
          (Category.comp_id f)) =
      (rootedCoefficientTotal data D U f).map ((rootedCoefficientTotalUnit data D U S).hom.app A) :=
  Subtype.ext (rootedCoefficientTotalTower_leftUnit_val data D U f A)

/-- A rooted tower ending with identity is the strict fixed unit evaluated
at the rooted coefficient image.
Triangle lemma for rootedCoefficientTotalPseudofunctor in Construction 7.4.
The fixed data of Setting 7.1 use the polynomial mode with only total operations. -/
theorem rootedCoefficientTotalTower_rightUnit {S T : Over X} (f : T ⟶ S)
    (A : FixedTotal D U (rootedData data S)) :
    (rootedCoefficientTotalTower data D U f (𝟙 T)).hom.app A ≫
        eqToHom (congrArg (fun a : T ⟶ S => (rootedCoefficientTotal data D U a).obj A)
          (Category.id_comp f)) =
      (rootedCoefficientTotalUnit data D U T).hom.app ((rootedCoefficientTotal data D U f).obj A) := by
  apply Subtype.ext
  let I := (rootedCoefficientTotalIteratedInclusion data D U f (𝟙 T)).app A
  let α := Category.id_comp f
  let B := (rootedCoefficientTotal data D U f).obj A
  let G := totalCoefficientChange D U.ctx (𝟙 T.left)
  let r := (rootedCoefficientTotalInclusion data D U f).hom.app A
  let rId := (rootedCoefficientTotalInclusion data D U (𝟙 T)).hom.app B
  let rComp := (rootedCoefficientTotalInclusion data D U (𝟙 T ≫ f)).hom.app A
  let t := (rootedCoefficientTotalTower data D U f (𝟙 T)).hom.app A
  let c := eqToHom (congrArg (fun a : T ⟶ S => (rootedCoefficientTotal data D U a).obj A) α)
  let c₀ := eqToHom (congrArg (fun a : T ⟶ S =>
    (totalCoefficientChange D U.ctx a.left).obj A.val) α)
  let n := (totalCoefficientTower D U.ctx f.left (𝟙 T.left)).hom.app A.val
  let unit := (rootedCoefficientTotalUnit data D U T).hom.app B
  let nUnit := (totalCoefficientUnit D U.ctx T.left).hom
  have tSquare : I.hom ≫ t.val = n ≫ rComp :=
    rootedCoefficientTotalTower_square data D U f (𝟙 T) A
  have cSquare : rComp ≫ c.val = c₀ ≫ r :=
    rootedCoefficientTotalInclusion_cast data D U α A
  have native : n ≫ c₀ = nUnit.app ((totalCoefficientChange D U.ctx f.left).obj A.val) :=
    totalCoefficientTower_rightUnit D U.ctx f.left A.val
  have unitSquare : rId ≫ unit.val = nUnit.app B.val :=
    rootedCoefficientTotalUnit_square data D U T B
  have natural : G.map r ≫ nUnit.app B.val =
      nUnit.app ((totalCoefficientChange D U.ctx f.left).obj A.val) ≫ r :=
    nUnit.naturality r
  exact transportTower_rightUnit G r rId I t.val c.val rComp r n c₀ unit.val
    (nUnit.app ((totalCoefficientChange D U.ctx f.left).obj A.val)) (nUnit.app B.val)
    rfl tSquare cSquare native unitSquare natural

end SHIGURE.PolynomialRealizations.FixedShared
