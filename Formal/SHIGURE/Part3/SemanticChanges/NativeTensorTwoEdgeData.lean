import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumersExamples

/-! # Two original integral tensor changes -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- The existing total fiber of the original shared tensor data. -/
abbrev TwoEdgeFixedTotal :=
  FixedTotal theories.{0} names (@representative) (@representative_eq) (@sharedWitness) scalars sharedData

/-- The second independently defined original fixed map collapses the same free
carrier, and acts by five on the other variable carrier. -/
def secondFixedMap : fixedObject scalars ⟶ fixedObject scalars :=
  fixedMap scalars 0 5

/-- The second original change enters the same variable-theory total fiber. -/
def secondEdge : object ⟶ object :=
  fixedTotalVertical theories names representative representative_eq sharedWitness scalars sharedData
    (show Index.{0} from Discrete.mk PUnit.unit) secondFixedMap

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
