import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawRoot
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeChain
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAction

/-! # The two original ordinary Tensor changes in the integral coefficient row -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate

/-- Apply native identity scalar extension to both original changes and their common model. -/
noncomputable def chainAtRoot :=
  (changeNerveMap (fixtureCoefficient (𝟙 scalars) sharedData) 2).obj originalChain

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
