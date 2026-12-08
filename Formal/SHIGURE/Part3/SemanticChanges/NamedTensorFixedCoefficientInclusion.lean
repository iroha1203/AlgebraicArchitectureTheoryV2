import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAction

/-! # Read the rooted coefficient action in the native model category -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The whole fixed tensor model and its maps include in the native category. -/
abbrev rootedInclusion (names : Subsignature K P.signature) (S : Under R) :
    FixedModels names S.right (rootedData data S) ⥤ Models P S.right :=
  Functor.Fiber.fiberInclusion

/-- The actual rebase compares native extension with the action on the
specified fixed fiber, naturally on all maps. -/
def rootedCoefficientInclusion (names : Subsignature K P.signature)
    {S T : Under R} (f : S ⟶ T) :
    rootedInclusion data names S ⋙ coefficientChange P f.right ≅
      rootedCoefficient data names f ⋙ rootedInclusion data names T :=
  Functor.isoWhiskerLeft (fixedCoefficientChange names f.right (rootedData data S))
    (rebaseInclusion names T.right (rootedDataMap data f))

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
