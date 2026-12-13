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

/-- Fix the integral value datum and length two for the source of the mixed transport example in
Theorem 7.7. -/
private abbrev originalPathType := FixedRawPaths chosen names (R := op base) valueData 2
/-- Use the reduced value datum over the base modulo two for the common target of both routes in
Theorem 7.7. -/
private abbrev reducedPathType := FixedRawPaths chosen names (R := op modTwoBase) reducedData 2

/-- Apply the supported identity restriction over the integers before changing coefficients in the
two-edge test of Theorem 7.7. -/
private def contextAtInteger : originalPathType ⥤ originalPathType :=
  fixedContextPaths chosen (FixedContextSupport.id chosen names) valueData 2

/-- Use the same identity support after reduction modulo two to form the opposite route in the
Theorem 7.7 test. -/
private def contextAtModTwo : reducedPathType ⥤ reducedPathType :=
  fixedContextPaths chosen (FixedContextSupport.id chosen names) reducedData 2

/-- Transport both original edges along reduction modulo two using the defining equality of the
fixed data in Theorem 7.7. -/
private def coefficient : originalPathType ⥤ reducedPathType :=
  fixedCoefficientPaths chosen names reduction.op (A := valueData) (B := reducedData) rfl 2

/-- The original two-edge path is sent along the coefficient route after context restriction. -/
def contextThenCoefficient : reducedPathType := (contextAtInteger ⋙ coefficient).obj twoOriginalPath

/-- The same original two-edge path is sent along the opposite order of the same operations. -/
def coefficientThenContext : reducedPathType := (coefficient ⋙ contextAtModTwo).obj twoOriginalPath

/-- Specialize the mixed comparison of Theorem 7.7 to identity support and reduction modulo two for
evaluation at the original path. -/
private def mixedCell : contextAtInteger ⋙ coefficient ≅ coefficient ⋙ contextAtModTwo :=
  fixedCoefficientContextPaths chosen (U := ctx) (V := ctx) (R := op base) (S := op modTwoBase)
    (FixedContextSupport.id chosen names) reduction.op (A := valueData) (B := reducedData) rfl 2

/-- The native mixed comparison uses the whole transported paths, including their intermediate isomorphism. -/
def mixedComparison : contextThenCoefficient ≅ coefficientThenContext := mixedCell.app twoOriginalPath

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.MixedTwoEdgeExample
