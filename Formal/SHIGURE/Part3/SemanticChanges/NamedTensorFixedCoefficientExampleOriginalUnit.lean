import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientExampleData
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientOriginalUnit

/-! # The actual native unit identifying the rooted object with the original model -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NamedDataIso

/-- The rooted model compares to the original integral model by its actual native scalar unit. -/
abbrev originalAtRootUnit :=
  originalFixedModelScalarUnit (P := theory) fixedNames integralScalars integralDatum
    (fixedObject integralScalars)

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
