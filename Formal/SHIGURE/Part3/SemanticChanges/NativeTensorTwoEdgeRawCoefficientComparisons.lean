import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawData
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientTower
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawCoefficientOrdinalComparisons

/-! # The original coefficient comparisons on the complete nonflat raw path -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate

/-- Fix the integral theory diagram for the unit and composition comparisons on the raw path of
Theorem 7.7. -/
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

local notation "towerInnerFace" =>
  rootedRawPathCoefficientTower_simplex integralTheories names (@representative) (@representative_eq)
    (@sharedWitness) sharedData reduceFour reduceTwo (SimplexCategory.δ (n := 1) 1)

/-- The actual two successive quotient maps give the original tower on this
complete raw path and commute with the internal face that composes its edges. -/
theorem path_tower_inner_face : type_of% (And.intro path_tower_readout towerInnerFace) :=
  ⟨path_tower_readout, towerInnerFace⟩

/-- The two internal-face pastings agree on the same original nonflat two-edge path. -/
theorem path_tower_inner_face_onPath :
    type_of% (EvaluatedTransportCompositeSimplexLaw.components path_tower_inner_face.2 path) :=
  EvaluatedTransportCompositeSimplexLaw.components path_tower_inner_face.2 path

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
