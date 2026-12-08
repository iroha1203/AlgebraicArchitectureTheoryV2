import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientExampleOriginalUnit

/-! # The native unit on the entire actual original shared datum -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NamedDataIso

/-- The original model unit induces the actual shared scalar unit, including at the original constant. -/
theorem originalAtRootUnit_reduct :
    type_of% (originalFixedModelScalarUnit_reduct (P := theory) fixedNames integralScalars integralDatum
      (fixedObject integralScalars)) :=
  originalFixedModelScalarUnit_reduct (P := theory) fixedNames integralScalars integralDatum
    (fixedObject integralScalars)

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
