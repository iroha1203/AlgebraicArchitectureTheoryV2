import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerLeftPasting

/-! # Read the second of the two fixed three-stage tower composites -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)
  (names : Subsignature K P.signature)

/-- With the same three actual refixes, the fixed path combining the final
two steps first reads as the corresponding original native path. -/
theorem rootedCoefficientTower_right_pasting {S T U V : Under R}
    (f : S ⟶ T) (g : T ⟶ U) (h : U ⟶ V)
    (A : FixedModels names S.right (rootedData data S)) :
    let H := coefficientChange P h.right
    let B := (rootedCoefficient data names f).obj A
    let C := (rootedCoefficient data names g).obj B
    let t := (rootedCoefficientTower data names g h).hom.app B
    let t' := (rootedCoefficientTower data names f (g ≫ h)).hom.app A
    (H.map ((rootedCoefficientIteratedInclusion data names f g).hom.app A) ≫
        (rootedCoefficientInclusion data names h).hom.app C) ≫ t.val ≫ t'.val =
      (modelScalarTower P g.right h.right).hom.app ((coefficientChange P f.right).obj A.val) ≫
        (modelScalarTower P f.right (g ≫ h).right).hom.app A.val ≫
        (rootedCoefficientInclusion data names (f ≫ (g ≫ h))).hom.app A := by
  dsimp only
  let G := coefficientChange P g.right
  let H := coefficientChange P h.right
  let GH := coefficientChange P (g ≫ h).right
  let B := (rootedCoefficient data names f).obj A
  let C := (rootedCoefficient data names g).obj B
  let rf := (rootedCoefficientInclusion data names f).hom.app A
  let rg := (rootedCoefficientInclusion data names g).hom.app B
  let rh := (rootedCoefficientInclusion data names h).hom.app C
  let rgh := (rootedCoefficientInclusion data names (g ≫ h)).hom.app B
  let t := (rootedCoefficientTower data names g h).hom.app B
  let t' := (rootedCoefficientTower data names f (g ≫ h)).hom.app A
  let n := (modelScalarTower P g.right h.right).hom
  have gstep : (H.map rg ≫ rh) ≫ t.val = n.app B.val ≫ rgh :=
    rootedCoefficientTower_square data names g h B
  have natural : H.map (G.map rf) ≫ n.app B.val =
      n.app ((coefficientChange P f.right).obj A.val) ≫ GH.map rf :=
    n.naturality rf
  have fstep : (GH.map rf ≫ rgh) ≫ t'.val =
      (modelScalarTower P f.right (g ≫ h).right).hom.app A.val ≫
        (rootedCoefficientInclusion data names (f ≫ (g ≫ h))).hom.app A :=
    rootedCoefficientTower_square data names f (g ≫ h) A
  change (H.map (G.map rf ≫ rg) ≫ rh) ≫ t.val ≫ t'.val = _
  calc
    _ = H.map (G.map rf) ≫ ((H.map rg ≫ rh) ≫ t.val) ≫ t'.val := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (H.map (G.map rf) ≫ n.app B.val) ≫ rgh ≫ t'.val := by
      rw [gstep]
      simp only [Category.assoc]
    _ = n.app ((coefficientChange P f.right).obj A.val) ≫
        ((GH.map rf ≫ rgh) ≫ t'.val) := by
      rw [natural]
      simp only [Category.assoc]
    _ = _ := by rw [fstep]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
