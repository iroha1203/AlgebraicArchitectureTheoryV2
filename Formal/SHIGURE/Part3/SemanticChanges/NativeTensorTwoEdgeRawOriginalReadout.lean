import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeRawData
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeExample
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveRootReadout

/-! # Read the complete primitive path in the actual original integral models -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge

open CategoryTheory TensorRealization NamedDataIso NativeFixedTotalGate

/-- Include the fiber over the rooted integral datum to compare the evaluated raw path with the
original chain in Theorem 7.7. -/
private noncomputable abbrev rootInclusion := ambientInclusion scalars (rootedData sharedData integral)

/-- The reconstructed primitive path included in the actual original total category. -/
noncomputable def ambientPath :=
  (changeNerveMap rootInclusion 2).obj ((evaluation integral).functor.obj path)

/-- The actual native scalar unit identifies the readout with the complete original chain. -/
noncomputable def path_original :=
  changeNerveOriginalReadout
    (A := TwoEdgeFixedTotal) (B := FixedAt scalars (rootedData sharedData integral))
    (C := OriginalTotal scalars)
    (fixtureCoefficient (𝟙 scalars) sharedData) rootInclusion
    (ambientInclusion scalars sharedData) (mixedTotalCoefficientChange theories (𝟙 scalars))
    (fixtureCoefficient_ambient_square (𝟙 scalars) sharedData)
    (mixedTotalCoefficientUnit theories scalars)
    originalChain ((evaluation integral).functor.obj path) path_at_root

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate.RawTwoEdge
