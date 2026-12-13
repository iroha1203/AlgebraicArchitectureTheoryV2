import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawRoot

/-! # Refix the original whole integral Tensor model and its first change -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.TotalCoefficientFixture

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate RawTwoEdge

/-- Rebase along the inverse coefficient unit for the shared datum so the Setting 7.1 test uses the
original integral model and arrow. -/
private noncomputable abbrev originalRebase :=
  rebaseTotal theories.{0} names (@representative) (@representative_eq) (@sharedWitness)
    scalars (fixedDataUnit scalars sharedData).symm

/-- Refix the original whole total object at the prescribed integral-root datum. -/
noncomputable def modelAtRoot := originalRebase.obj object

/-- The actual refix identifies this object with the same whole original model. -/
noncomputable def originalModelIso :=
  ((rebaseTotalInclusion theories.{0} names (@representative) (@representative_eq) (@sharedWitness)
    scalars (fixedDataUnit scalars sharedData).symm).app object).symm

/-- Keep the first actual change, including its noninvertible state map, at the same refixed datum. -/
noncomputable def changeAtRoot := originalRebase.map positive.{0}

/-- The refixed arrow is the full original total map read through the actual model comparison. -/
theorem change_at_root_original :
    type_of% (rebaseTotal_map theories.{0} names (@representative) (@representative_eq) (@sharedWitness)
      scalars (fixedDataUnit scalars sharedData).symm positive.{0}) :=
  rebaseTotal_map theories.{0} names (@representative) (@representative_eq) (@sharedWitness)
    scalars (fixedDataUnit scalars sharedData).symm positive.{0}

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.TotalCoefficientFixture
