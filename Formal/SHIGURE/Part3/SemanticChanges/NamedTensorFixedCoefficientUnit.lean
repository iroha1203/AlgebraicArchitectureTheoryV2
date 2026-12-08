import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientUnitComponent

/-! # The natural scalar unit on the rooted fixed tensor fiber -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The coefficient unit is natural on every original fixed tensor map. -/
def rootedCoefficientUnit (names : Subsignature K P.signature) (S : Under R) :
    rootedCoefficient data names (𝟙 S) ≅ 𝟭 (FixedModels names S.right (rootedData data S)) := by
  let changed := fixedCoefficientChange names (𝟙 S.right) (rootedData data S)
  let incl : FixedModels names S.right (rootedData data S) ⥤ Models P S.right :=
    Functor.Fiber.fiberInclusion
  let refixed := Functor.isoWhiskerLeft changed
    (rebaseInclusion names S.right (rootedDataMap data (𝟙 S)))
  let native := Functor.isoWhiskerLeft incl (modelScalarUnit P S.right)
  refine NatIso.ofComponents (rootedCoefficientUnitComponent data names S) ?_
  intro A B h
  exact Subtype.ext ((refixed.symm ≪≫ native).hom.naturality h)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
