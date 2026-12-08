import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeExample
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeCoefficients

/-! # The shared residue coefficient arrows in the specified tensor example -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory

/-- The specified example uses the common intermediate coefficient algebra. -/
abbrev fourScalars : CommAlgCat.{0} ℤ := NativeFixedVariableGate.modFourScalars

/-- The two transports terminate at the common residue coefficient algebra. -/
abbrev twoScalars : CommAlgCat.{0} ℤ := NativeFixedVariableGate.modTwoScalars

/-- The original integral specified model uses the common reduction modulo four. -/
abbrev toFour : scalars ⟶ fourScalars := NativeFixedVariableGate.modFour

/-- The specified model uses the common further reduction modulo two. -/
abbrev fourToTwo : fourScalars ⟶ twoScalars := NativeFixedVariableGate.modFourToTwo

/-- The first coefficient arrow kills the nonzero integer four. -/
theorem toFour_kills_four : toFour.hom (4 : ℤ) = 0 := by
  change ((4 : ℤ) : ZMod 4) = 0
  decide

/-- The first specified coefficient action uses the common nonflat residue module. -/
theorem toFour_not_flat : ¬ Module.Flat ℤ (ZMod 4) :=
  NativeFixedVariableGate.modFour_not_flat

/-- The second specified coefficient action uses the same nonflat module structure as the common residue map. -/
theorem fourToTwo_not_flat :
    letI := fourToTwo.hom.toRingHom.toAlgebra
    ¬ Module.Flat (ZMod 4) (ZMod 2) :=
  NativeFixedVariableGate.modFourToTwo_not_flat

/-- The specified direct reduction is the common composite of the two coefficient arrows. -/
theorem toFour_comp_fourToTwo : toFour ≫ fourToTwo = NativeGateExamples.modTwo :=
  NativeFixedVariableGate.coefficientComposite_eq

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
