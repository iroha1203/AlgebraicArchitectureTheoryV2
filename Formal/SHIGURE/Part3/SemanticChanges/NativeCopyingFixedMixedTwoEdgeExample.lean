import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientContextPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNerveExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples

/-! # Nonflat transport of the original two noninvertible Copying edges -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.MixedTwoEdgeExample

open AlgebraicGeometry CategoryTheory Opposite
open CopyingFixedChosenComparisonFixture (chosen ctx names)
open CopyingPrimitiveExamples (base)
open CopyingTheory.FixedExamples (valueData)
open NativeCopyingChosenFixedComparisonExamples (twoOriginalPath)
open SHIGURE.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples (modTwoBase reduction)

/-- The prescribed shared sheaf is restricted along the original map from Spec (ℤ/2). -/
abbrev reducedData := Copying.restrictStructure reduction valueData

private abbrev originalPathType := FixedRawPaths chosen names (R := op base) valueData 2
private abbrev reducedPathType := FixedRawPaths chosen names (R := op modTwoBase) reducedData 2

private def contextAtInteger : originalPathType ⥤ originalPathType :=
  fixedContextPaths chosen (FixedContextSupport.id chosen names) valueData 2

private def contextAtModTwo : reducedPathType ⥤ reducedPathType :=
  fixedContextPaths chosen (FixedContextSupport.id chosen names) reducedData 2

private def coefficient : originalPathType ⥤ reducedPathType :=
  fixedCoefficientPaths chosen names reduction.op (A := valueData) (B := reducedData) rfl 2

/-- The original two-edge path is sent along the coefficient route after context restriction. -/
def contextThenCoefficient : reducedPathType := (contextAtInteger ⋙ coefficient).obj twoOriginalPath

/-- The same original two-edge path is sent along the opposite order of the same operations. -/
def coefficientThenContext : reducedPathType := (coefficient ⋙ contextAtModTwo).obj twoOriginalPath

private def mixedCell : contextAtInteger ⋙ coefficient ≅ coefficient ⋙ contextAtModTwo :=
  fixedCoefficientContextPaths chosen (U := ctx) (V := ctx) (R := op base) (S := op modTwoBase)
    (FixedContextSupport.id chosen names) reduction.op (A := valueData) (B := reducedData) rfl 2

/-- The native mixed comparison uses the whole transported paths, including their intermediate isomorphism. -/
def mixedComparison : contextThenCoefficient ≅ coefficientThenContext := mixedCell.app twoOriginalPath

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.MixedTwoEdgeExample
