import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientPseudofunctor

/-! # Read the actual rooted scalar comparisons on the whole fixed reduct -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K) (names : Subsignature K P.signature)

/-- After the generated refix, the rooted unit reads as the native model unit on the whole fixed reduct. -/
theorem rootedCoefficientUnit_reduct (S : Under R) (X : FixedModels names S.right (rootedData data S)) :
    (fixedReduct names S.right).map
        ((rootedCoefficientInclusion data names (𝟙 S)).hom.app X ≫
          ((rootedCoefficientUnit data names S).hom.app X).val) =
      (fixedReduct names S.right).map ((modelScalarUnit P S.right).hom.app X.val) := by
  let refix := (rootedCoefficientInclusion data names (𝟙 S)).app X
  let native := (modelScalarUnit P S.right).hom.app X.val
  change (fixedReduct names S.right).map (refix.hom ≫ refix.inv ≫ native) =
    (fixedReduct names S.right).map native
  rw [Iso.hom_inv_id_assoc]

/-- The native model tower gives the whole reduct of the actual rooted comparator and its endpoint refixes. -/
theorem rootedCoefficientTower_reduct {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (X : FixedModels names S.right (rootedData data S)) :
    (fixedReduct names U.right).map
        ((rootedCoefficientIteratedInclusion data names f g).hom.app X ≫
          ((rootedCoefficientTower data names f g).hom.app X).val) =
      (fixedReduct names U.right).map
        ((modelScalarTower P f.right g.right).hom.app X.val ≫
          (rootedCoefficientInclusion data names (f ≫ g)).hom.app X) :=
  congrArg (fixedReduct names U.right).map (rootedCoefficientTower_square data names f g X)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
