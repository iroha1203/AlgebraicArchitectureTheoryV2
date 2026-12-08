import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeCoefficients

/-! # The concrete coefficient actions on the ordinary fixed Tensor datum -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- The complete original shared datum extended to the intermediate coefficients. -/
noncomputable abbrev sharedModFour := (fixedDataChange modFour).obj sharedData

/-- The complete shared datum under both reductions. -/
noncomputable abbrev sharedSuccessive := (fixedDataChange modFourToTwo).obj sharedModFour

/-- The complete shared datum under the composite reduction. -/
noncomputable abbrev sharedDirect := (fixedDataChange (modFour ≫ modFourToTwo)).obj sharedData

/-- The first original fixed coefficient functor. -/
noncomputable abbrev firstFixedChange := fixtureCoefficient modFour sharedData

/-- The second original fixed coefficient functor. -/
noncomputable abbrev secondFixedChange := fixtureCoefficient modFourToTwo sharedModFour

/-- The two original fixed coefficient actions in succession. -/
noncomputable def successiveFixedChange := firstFixedChange ⋙ secondFixedChange

/-- The original direct fixed coefficient action along the literal composite. -/
noncomputable def directFixedChange := fixtureCoefficient (modFour ≫ modFourToTwo) sharedData

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
