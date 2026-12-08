import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientReductReadout
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientExampleData

/-! # Whole rooted nonflat tower on the original integral Tensor model -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NamedDataIso

private abbrev fourRoot : Under integralScalars := Under.mk modFour
private abbrev twoRoot : Under integralScalars := Under.mk (modFour ≫ modFourToTwo)
private def reduceFour : integralRoot ⟶ fourRoot := Under.homMk modFour (Category.id_comp _)
private def reduceTwo : fourRoot ⟶ twoRoot := Under.homMk modFourToTwo rfl

/-- The rooted ℤ → ℤ/4 → ℤ/2 comparator reads as the original native tower on the same integral model. -/
theorem originalRootedNonflatTower_reduct :
    type_of% (rootedCoefficientTower_reduct (P := theory)
      integralDatum fixedNames reduceFour reduceTwo originalAtRoot) :=
  rootedCoefficientTower_reduct (P := theory) integralDatum fixedNames reduceFour reduceTwo originalAtRoot

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
