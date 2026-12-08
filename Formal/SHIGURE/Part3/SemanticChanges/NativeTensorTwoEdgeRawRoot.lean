import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeData
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeCoefficients

/-! # The original two scalar reductions as rooted coefficient maps -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory NativeFixedTotalGate

/-- The coefficient object at the original integral datum. -/
abbrev integral : Under scalars := Under.mk (𝟙 scalars)

/-- The coefficient object after the original reduction modulo four. -/
abbrev moduloFour : Under scalars := Under.mk modFour

/-- The coefficient object after the two original reductions. -/
abbrev moduloTwo : Under scalars := Under.mk (modFour ≫ modFourToTwo)

/-- The original integral reduction as a rooted coefficient map. -/
def reduceFour : integral ⟶ moduloFour := Under.homMk modFour (Category.id_comp _)

/-- The original second reduction as a rooted coefficient map. -/
def reduceTwo : moduloFour ⟶ moduloTwo := Under.homMk modFourToTwo rfl

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
