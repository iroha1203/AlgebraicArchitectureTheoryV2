import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAction

/-! # The actual data unit of the rooted coefficient action -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- For the identity coefficient map the rooted comparison is precisely
the original scalar unit, including all primitive data. -/
theorem rootedDataMap_id (S : Under R) :
    rootedDataMap data (𝟙 S) = fixedDataUnit S.right (rootedData data S) := by
  apply Iso.ext
  change (fixedDataComposition S.hom (𝟙 S.right) data).hom ≫ 𝟙 (rootedData data S) =
    (fixedDataUnit S.right (rootedData data S)).hom
  letI : Algebra R S.right := S.hom.hom.toRingHom.toAlgebra
  have comparison : (fixedDataComposition S.hom (𝟙 S.right) data).hom =
      (fixedDataUnit S.right (rootedData data S)).hom :=
    structureScalarTower_rightUnit (k := R) (R := S.right) data
  exact (Category.comp_id (fixedDataComposition S.hom (𝟙 S.right) data).hom).trans comparison

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
