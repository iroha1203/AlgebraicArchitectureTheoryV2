import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTower
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientUnit

/-! # Right unit coherence on the rooted fixed tensor fiber -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory CategoryTheory.Bicategory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The fixed tower along an identity agrees with the fixed unit at the
coefficient image, with the composite index identified by the category law. -/
theorem rootedCoefficientTower_right_unit (names : Subsignature K P.signature)
    {S T : Under R} (f : S ⟶ T) (A : FixedModels names S.right (rootedData data S)) :
    (rootedCoefficientTower data names f (𝟙 T)).hom.app A ≫
        eqToHom (congrArg
          (fun h : S ⟶ T => (rootedCoefficient data names h).obj A) (Category.comp_id f)) =
      (rootedCoefficientUnit data names T).hom.app ((rootedCoefficient data names f).obj A) := by
  change _ ≫ 𝟙 _ = _
  refine (Category.comp_id _).trans ?_
  apply Subtype.ext
  let refix := (rootedCoefficientInclusion data names f).app A
  let B := (rootedCoefficient data names f).obj A
  let refixId := (rootedCoefficientInclusion data names (𝟙 T)).app B
  let unit := modelScalarUnit P T.right
  have tower :
      (modelScalarTower P f.right (𝟙 T.right)).hom.app A.val =
        unit.hom.app ((coefficientChange P f.right).obj A.val) := by
    let nativeRows := (tensorRows k).coeff (Opposite.op P)
    have coherence := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans
      (nativeRows.mapComp_id_right_inv f.right.toLoc)) A.val
    simpa [nativeRows, Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom, Category.assoc]
      using coherence
  change
    (refixId.inv ≫ (coefficientChange P (𝟙 T.right)).map refix.inv) ≫
        (modelScalarTower P f.right (𝟙 T.right)).hom.app A.val ≫ refix.hom =
      refixId.inv ≫ unit.hom.app B.val
  have natural :
      (coefficientChange P (𝟙 T.right)).map refix.inv ≫
          unit.hom.app ((coefficientChange P f.right).obj A.val) =
        unit.hom.app B.val ≫ refix.inv :=
    unit.hom.naturality refix.inv
  rw [Category.assoc, tower, ← Category.assoc ((coefficientChange P (𝟙 T.right)).map refix.inv)]
  refine (congrArg (fun h => refixId.inv ≫ h ≫ refix.hom) natural).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
