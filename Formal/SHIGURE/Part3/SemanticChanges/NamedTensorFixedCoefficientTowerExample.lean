import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientOriginalReadout
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientExampleOriginalUnit

/-! # Whole rooted nonflat tower on the original integral Tensor model -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NamedDataIso

/-- The scalar datum obtained from the integers by reduction modulo four. -/
private abbrev fourRoot : Under integralScalars := Under.mk modFour
/-- The scalar datum obtained by both successive reductions from the integers. -/
private abbrev twoRoot : Under integralScalars := Under.mk (modFour ≫ modFourToTwo)
/-- The original first reduction as an arrow of the rooted coefficient base. -/
private def reduceFour : integralRoot ⟶ fourRoot := Under.homMk modFour (Category.id_comp _)
/-- The original nonflat second reduction as an arrow of the same rooted base. -/
private def reduceTwo : fourRoot ⟶ twoRoot := Under.homMk modFourToTwo rfl

/-- The rooted ℤ → ℤ/4 → ℤ/2 comparator reads as the original native tower on the same integral model. -/
theorem originalRootedNonflatTower_reduct :
    type_of% (rootedCoefficientTower_original_reduct (P := theory)
      integralDatum fixedNames reduceFour reduceTwo originalAtRoot originalAtRootUnit) :=
  rootedCoefficientTower_original_reduct (P := theory) integralDatum fixedNames reduceFour reduceTwo originalAtRoot originalAtRootUnit

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
