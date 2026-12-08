import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientOriginalReadout
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientExampleOriginalUnit

/-! # Whole rooted unit on the original integral Tensor model -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NamedDataIso

/-- The rooted unit on the actual integral original model reads as the native unit on its whole reduct. -/
theorem originalRootedUnit_reduct :
    type_of% (rootedCoefficientUnit_original_reduct (P := theory)
      integralDatum fixedNames integralRoot originalAtRoot originalAtRootUnit) :=
  rootedCoefficientUnit_original_reduct (P := theory) integralDatum fixedNames integralRoot originalAtRoot originalAtRootUnit

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
