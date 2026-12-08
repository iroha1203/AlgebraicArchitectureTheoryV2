import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientInclusion

/-! # Compare iterated and direct coefficient transport in the native category -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The two generated rebases compare with the successive original
coefficient functors on every fixed model and map. -/
def rootedCoefficientIteratedInclusion (names : Subsignature K P.signature)
    {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) :
    rootedInclusion data names S ⋙ (coefficientChange P f.right ⋙ coefficientChange P g.right) ≅
      (rootedCoefficient data names f ⋙ rootedCoefficient data names g) ⋙
        rootedInclusion data names U :=
  Functor.isoWhiskerRight (rootedCoefficientInclusion data names f)
      (coefficientChange P g.right) ≪≫
    Functor.isoWhiskerLeft (rootedCoefficient data names f)
      (rootedCoefficientInclusion data names g)

/-- The original native scalar tower and the actual rebase comparisons
identify the two included generated coefficient actions. -/
def rootedCoefficientTowerInclusion (names : Subsignature K P.signature)
    {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) :
    (rootedCoefficient data names f ⋙ rootedCoefficient data names g) ⋙
        rootedInclusion data names U ≅
      rootedCoefficient data names (f ≫ g) ⋙ rootedInclusion data names U :=
  (rootedCoefficientIteratedInclusion data names f g).symm ≪≫
    Functor.isoWhiskerLeft (rootedInclusion data names S) (modelScalarTower P f.right g.right) ≪≫
      rootedCoefficientInclusion data names (f ≫ g)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
