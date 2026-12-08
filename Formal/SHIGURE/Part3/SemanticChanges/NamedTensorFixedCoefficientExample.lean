import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientReductReadout
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientExampleData

/-! # Whole rooted unit on the original integral Tensor model -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NamedDataIso

/-- The rooted unit on the actual integral original model reads as the native unit on its whole reduct. -/
theorem originalRootedUnit_reduct :
    type_of% (rootedCoefficientUnit_reduct (P := theory)
      integralDatum fixedNames integralRoot originalAtRoot) :=
  rootedCoefficientUnit_reduct (P := theory) integralDatum fixedNames integralRoot originalAtRoot

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
