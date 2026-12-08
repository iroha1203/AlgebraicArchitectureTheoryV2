import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawOriginalTower
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientNativeReadout

/-! # Both nonflat coefficient changes on the same original ordinary Tensor path -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate

/-- Apply the first original quotient to the full primitive path, including its specified gluing. -/
noncomputable def modFourPath :=
  (rootedRawPathCoefficient theories.{0} names (@representative) (@representative_eq)
    (@sharedWitness) sharedData reduceFour 2).obj path

private abbrev first_readout (i : Fin 2) :=
  rootedRawPathCoefficient_nativeAdjacent theories.{0} names (@representative) (@representative_eq)
    (@sharedWitness) sharedData reduceFour path i

private abbrev second_readout (i : Fin 2) :=
  rootedRawPathCoefficient_nativeAdjacent theories.{0} names (@representative) (@representative_eq)
    (@sharedWitness) sharedData reduceTwo modFourPath i

/-- On the same primitive path, the native tower comparison commutes with
reading the whole original chain, and both reductions give the native map
of each adjacent edge with its specified endpoint identifications. -/
theorem path_nonflat_readout (i : Fin 2) :
    type_of% (And.intro original_tower_readout (And.intro (first_readout i) (second_readout i))) :=
  ⟨original_tower_readout, first_readout i, second_readout i⟩

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
