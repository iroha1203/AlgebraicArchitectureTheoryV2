import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerRightPasting

/-! # Associativity of scalar change on the rooted fixed tensor fiber -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)
  (names : Subsignature K P.signature)

/-- Both orders of comparison for three fixed coefficient changes agree at
every model, with the composite arrow identified by associativity in the base. -/
theorem rootedCoefficientTower_assoc {S T U V : Under R}
    (f : S ⟶ T) (g : T ⟶ U) (h : U ⟶ V)
    (A : FixedModels names S.right (rootedData data S)) :
    (rootedCoefficient data names h).map ((rootedCoefficientTower data names f g).hom.app A) ≫
        (rootedCoefficientTower data names (f ≫ g) h).hom.app A ≫
        eqToHom (congrArg (fun a : S ⟶ V => (rootedCoefficient data names a).obj A)
          (Category.assoc f g h)) =
      (rootedCoefficientTower data names g h).hom.app ((rootedCoefficient data names f).obj A) ≫
        (rootedCoefficientTower data names f (g ≫ h)).hom.app A := by
  change _ ≫ _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  apply Subtype.ext
  let H := coefficientChange P h.right
  let C := (rootedCoefficient data names g).obj ((rootedCoefficient data names f).obj A)
  let refix := H.mapIso ((rootedCoefficientIteratedInclusion data names f g).app A) ≪≫
    (rootedCoefficientInclusion data names h).app C
  apply (Iso.cancel_iso_hom_left refix _ _).1
  change refix.hom ≫
      ((rootedCoefficient data names h).map ((rootedCoefficientTower data names f g).hom.app A)).val ≫
      ((rootedCoefficientTower data names (f ≫ g) h).hom.app A).val =
    refix.hom ≫
      ((rootedCoefficientTower data names g h).hom.app ((rootedCoefficient data names f).obj A)).val ≫
      ((rootedCoefficientTower data names f (g ≫ h)).hom.app A).val
  refine (rootedCoefficientTower_leftPasting data names f g h A).trans
    (Eq.trans ?_ (rootedCoefficientTower_rightPasting data names f g h A).symm)
  have native :
      H.map ((modelScalarTower P f.right g.right).hom.app A.val) ≫
          (modelScalarTower P (f ≫ g).right h.right).hom.app A.val =
        (modelScalarTower P g.right h.right).hom.app ((coefficientChange P f.right).obj A.val) ≫
          (modelScalarTower P f.right (g ≫ h).right).hom.app A.val := by
    letI : Algebra S.right T.right := f.right.hom.toRingHom.toAlgebra
    letI : Algebra T.right U.right := g.right.hom.toRingHom.toAlgebra
    letI : Algebra U.right V.right := h.right.hom.toRingHom.toAlgebra
    letI : Algebra S.right U.right := (f ≫ g).right.hom.toRingHom.toAlgebra
    letI : Algebra T.right V.right := (g ≫ h).right.hom.toRingHom.toAlgebra
    letI : Algebra S.right V.right := (f ≫ (g ≫ h)).right.hom.toRingHom.toAlgebra
    letI : IsScalarTower S.right T.right U.right := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower T.right U.right V.right := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower S.right T.right V.right := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower S.right U.right V.right := IsScalarTower.of_algebraMap_eq' rfl
    apply ObjectProperty.hom_ext
    exact structureScalarTower_three (k := S.right) (R := T.right) (S := U.right)
      (T := V.right) A.val.obj
  simpa only [Category.assoc, H] using congrArg
    (fun a => a ≫ (rootedCoefficientInclusion data names (f ≫ (g ≫ h))).hom.app A) native

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
