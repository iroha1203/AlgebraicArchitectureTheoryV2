import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTower
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientUnit

/-! # Left unit coherence on the rooted fixed tensor fiber -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory CategoryTheory.Bicategory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The fixed tower starting at an identity agrees with extension of the
fixed unit, with the composite index identified by the category law. -/
theorem rootedCoefficientTower_left_unit (names : Subsignature K P.signature)
    {S T : Under R} (f : S ⟶ T) (A : FixedModels names S.right (rootedData data S)) :
    (rootedCoefficientTower data names (𝟙 S) f).hom.app A ≫
        eqToHom (congrArg
          (fun h : S ⟶ T => (rootedCoefficient data names h).obj A) (Category.id_comp f)) =
      (rootedCoefficient data names f).map ((rootedCoefficientUnit data names S).hom.app A) := by
  change _ ≫ 𝟙 _ = _
  refine (Category.comp_id _).trans ?_
  apply Subtype.ext
  let B := (rootedCoefficient data names (𝟙 S)).obj A
  let refix := (rootedCoefficientInclusion data names f).app A
  let refixAtB := (rootedCoefficientInclusion data names f).app B
  let refixId := (rootedCoefficientInclusion data names (𝟙 S)).app A
  let unit := (modelScalarUnit P S.right).app A.val
  have tower :
      (modelScalarTower P (𝟙 S.right) f.right).hom.app A.val =
        (coefficientChange P f.right).map unit.hom := by
    let nativeRows := (tensorRows k).coeff (Opposite.op P)
    have coherence := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans
      (nativeRows.mapComp_id_left_inv f.right.toLoc)) A.val
    simpa [nativeRows, Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom, Category.assoc]
      using coherence
  change
    (refixAtB.inv ≫ (coefficientChange P f.right).map refixId.inv) ≫
        (modelScalarTower P (𝟙 S.right) f.right).hom.app A.val ≫ refix.hom =
      refixAtB.inv ≫ (coefficientChange P f.right).map (refixId.inv ≫ unit.hom) ≫ refix.hom
  simp only [tower, Functor.map_comp, Category.assoc]

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
