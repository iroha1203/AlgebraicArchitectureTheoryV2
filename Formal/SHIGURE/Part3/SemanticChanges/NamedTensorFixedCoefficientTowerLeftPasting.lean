import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTower

/-! # Read the first of the two fixed three-stage tower composites -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)
  (names : Subsignature K P.signature)

/-- The included fixed tower intertwines the two generated refixes with
the original native tower. -/
theorem rootedCoefficientTower_square {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (A : FixedModels names S.right (rootedData data S)) :
    (rootedCoefficientIteratedInclusion data names f g).hom.app A ≫
        ((rootedCoefficientTower data names f g).hom.app A).val =
      (modelScalarTower P f.right g.right).hom.app A.val ≫
        (rootedCoefficientInclusion data names (f ≫ g)).hom.app A := by
  let iterated := (rootedCoefficientIteratedInclusion data names f g).app A
  let tower := (modelScalarTower P f.right g.right).app A.val
  let direct := (rootedCoefficientInclusion data names (f ≫ g)).app A
  change iterated.hom ≫ iterated.inv ≫ tower.hom ≫ direct.hom =
    tower.hom ≫ direct.hom
  exact Iso.hom_inv_id_assoc iterated _

/-- After the three actual refixes, the fixed path that first combines
the initial two steps reads as the corresponding original native path. -/
theorem rootedCoefficientTower_left_pasting {S T U V : Under R}
    (f : S ⟶ T) (g : T ⟶ U) (h : U ⟶ V)
    (A : FixedModels names S.right (rootedData data S)) :
    let H := coefficientChange P h.right
    let r := rootedCoefficientInclusion data names h
    let B := (rootedCoefficient data names g).obj ((rootedCoefficient data names f).obj A)
    let t := (rootedCoefficientTower data names f g).hom.app A
    let t' := (rootedCoefficientTower data names (f ≫ g) h).hom.app A
    (H.map ((rootedCoefficientIteratedInclusion data names f g).hom.app A) ≫
        r.hom.app B) ≫ ((rootedCoefficient data names h).map t).val ≫ t'.val =
      H.map ((modelScalarTower P f.right g.right).hom.app A.val) ≫
        (modelScalarTower P (f ≫ g).right h.right).hom.app A.val ≫
        (rootedCoefficientInclusion data names ((f ≫ g) ≫ h)).hom.app A := by
  dsimp only
  let H := coefficientChange P h.right
  let r := rootedCoefficientInclusion data names h
  let B := (rootedCoefficient data names g).obj ((rootedCoefficient data names f).obj A)
  let C := (rootedCoefficient data names (f ≫ g)).obj A
  let t := (rootedCoefficientTower data names f g).hom.app A
  let t' := (rootedCoefficientTower data names (f ≫ g) h).hom.app A
  let r₂ := (rootedCoefficientIteratedInclusion data names f g).hom.app A
  let r₁ := (rootedCoefficientInclusion data names (f ≫ g)).hom.app A
  let n := (modelScalarTower P f.right g.right).hom.app A.val
  have natural : H.map t.val ≫ r.hom.app C =
      r.hom.app B ≫ ((rootedCoefficient data names h).map t).val :=
    r.hom.naturality t
  have step : (H.map r₁ ≫ r.hom.app C) ≫ t'.val =
      (modelScalarTower P (f ≫ g).right h.right).hom.app A.val ≫
        (rootedCoefficientInclusion data names ((f ≫ g) ≫ h)).hom.app A :=
    rootedCoefficientTower_square data names (f ≫ g) h A
  change (H.map r₂ ≫ r.hom.app B) ≫ ((rootedCoefficient data names h).map t).val ≫
      t'.val = _
  calc
    _ = (H.map r₂ ≫ H.map t.val) ≫ r.hom.app C ≫ t'.val := by
      simpa only [Category.assoc] using congrArg (fun a => H.map r₂ ≫ a ≫ t'.val)
        natural.symm
    _ = H.map n ≫ ((H.map r₁ ≫ r.hom.app C) ≫ t'.val) := by
      rw [← Functor.map_comp, rootedCoefficientTower_square data names f g A,
        Functor.map_comp]
      simp only [Category.assoc, n, r₁]
    _ = _ := by rw [step]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
