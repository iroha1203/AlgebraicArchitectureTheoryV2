import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerComponent
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerInclusion

/-! # The natural scalar tower on the rooted fixed tensor fiber -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The scalar-tower comparison is natural on every original fixed tensor map. -/
def rootedCoefficientTower (names : Subsignature K P.signature)
    {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) :
    rootedCoefficient data names f ⋙ rootedCoefficient data names g ≅
      rootedCoefficient data names (f ≫ g) := by
  refine NatIso.ofComponents (rootedCoefficientTowerComponent data names f g) ?_
  intro A B h
  exact Subtype.ext ((rootedCoefficientTowerInclusion data names f g).hom.naturality h)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
