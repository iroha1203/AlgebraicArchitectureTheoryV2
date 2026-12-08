import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorDataIsoRebase
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Coefficient maps between the specified tensor fibers

## Implementation notes

Index scalar maps by the under category of the coefficient ring of the given fixed datum.
Each target datum is its actual scalar image. Choosing target data separately would require
artificial comparison inputs to state the unit and tower.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- The fixed data at each coefficient ring are obtained from the original whole datum. -/
def rootedData (S : Under R) : TensorStructure S.right K :=
  (fixedDataChange S.hom).obj data

/-- Two successive extensions of the original data compare to the direct
extension at the target of the coefficient arrow. -/
def rootedDataMap {S T : Under R} (f : S ⟶ T) :
    (fixedDataChange f.right).obj (rootedData data S) ≅ rootedData data T :=
  fixedDataComposition S.hom f.right data ≪≫
    eqToIso (congrArg (fun g : R ⟶ T.right => (fixedDataChange g).obj data) (Under.w f))

/-- Extend an entire model and map, then fix the specified rooted datum
using the comparison constructed from the original scalar tower. -/
def rootedCoefficient (names : Subsignature K P.signature) {S T : Under R} (f : S ⟶ T) :
    FixedModels names S.right (rootedData data S) ⥤
      FixedModels names T.right (rootedData data T) :=
  fixedCoefficientChange names f.right (rootedData data S) ⋙
    rebase names T.right (rootedDataMap data f)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
