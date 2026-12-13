import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeCoefficients

/-! # The original integral model in its identity-rooted fixed fiber -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NamedDataIso

/-- Setting 7.1 tensor fixture. Take the integers as their own algebra to place the original model
in the fixed fiber before scalar extension. -/
abbrev integralScalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ

/-- The coefficient root corresponding to the original integral row. -/
abbrev integralRoot : Under integralScalars := Under.mk (𝟙 integralScalars)

/-- The whole original datum, including the shared constant. -/
def integralDatum : TensorStructure integralScalars fixedSignature :=
  (fixedReduct (P := theory) fixedNames integralScalars).obj (model integralScalars)

/-- Place the actual original model in its rooted row by native identity extension. -/
def originalAtRoot :
    FixedModels (P := theory) fixedNames integralRoot.right (rootedData integralDatum integralRoot) :=
  (fixedCoefficientChange (P := theory) fixedNames (𝟙 integralScalars) integralDatum).obj
    (fixedObject integralScalars)

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
