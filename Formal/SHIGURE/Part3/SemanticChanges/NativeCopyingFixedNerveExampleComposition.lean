import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNerveExample

/-! # Original κ on the two concrete Copying changes -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open PrimitiveComparisonExamples CopyingPrimitiveExamples CopyingFixedChosenComparisonFixture

/-- The original κ evaluates the composite of both actual native changes
on every section over the chosen affine test. -/
theorem twoOriginalEdges_compSection (x : LocallyConstant base Bool) :
    horizontalSection chosen (wholeHom ≫ secondTotal) stateSort (op nerveTest) x =
      Copying.nativeState base nerveTest false := by
  have κ := horizontalSection_comp (U := ctx) (R := op base)
    (A := source) (B := target) (C := target) chosen wholeHom secondTotal stateSort (op nerveTest) x
  rw [cast_eq] at κ
  exact κ.trans (secondSection (horizontalSection chosen wholeHom stateSort (op nerveTest) x))

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
