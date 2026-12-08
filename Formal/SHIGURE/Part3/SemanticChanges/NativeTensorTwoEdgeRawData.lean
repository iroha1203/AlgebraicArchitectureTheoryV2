import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawRootedChain

/-! # Reconstruct the original ordinary Tensor chain from a primitive path -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate

/-- The primitive-to-original evaluation used at all three coefficient objects. -/
noncomputable abbrev evaluation (S : Under scalars) :=
  fixedRawPathsEquivalence theories.{0} names (@representative) (@representative_eq)
    (@sharedWitness) S.right (rootedData sharedData S) 2

/-- The two original changes and their shared vertex give one complete primitive path. -/
noncomputable def path := (evaluation integral).inverse.obj chainAtRoot

/-- Reconstruction recovers the whole identity-extended original chain. -/
noncomputable def path_at_root := (evaluation integral).counitIso.app chainAtRoot

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
