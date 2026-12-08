import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawData
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientTower

/-! # The original coefficient comparisons on the complete nonflat raw path -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate

private abbrev integralTheories := theories.{0}

local notation "unitReadout" =>
  rootedRawPathCoefficientUnit_paste integralTheories names (@representative) (@representative_eq)
    (@sharedWitness) sharedData integral 2

local notation "towerReadout" =>
  rootedRawPathCoefficientTower_paste integralTheories names (@representative) (@representative_eq)
    (@sharedWitness) sharedData reduceFour reduceTwo 2

/-- The raw unit on the complete original path evaluates to the actual original coefficient unit. -/
theorem path_unit_readout : type_of% (congrArg (fun e => e.hom.app path) unitReadout) :=
  congrArg (fun e => e.hom.app path) unitReadout

/-- The same path reads the actual compositor for the two successive quotient maps. -/
theorem path_tower_readout : type_of% (congrArg (fun e => e.hom.app path) towerReadout) :=
  congrArg (fun e => e.hom.app path) towerReadout

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
