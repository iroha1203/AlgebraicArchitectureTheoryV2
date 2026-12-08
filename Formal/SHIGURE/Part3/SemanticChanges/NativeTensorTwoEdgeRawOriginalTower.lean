import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawOriginalReadout

/-! # Return the complete coefficient comparison to the original integral chain -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory

private abbrev native_naturality :=
  (changeNerveMapIso wholeComposition 2).hom.naturality path_original.hom

/-- The actual native coefficient comparison is natural along the whole
identification from the reconstructed primitive path to the original chain. -/
theorem original_tower_readout : type_of% native_naturality := native_naturality

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
