import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeFramedAtlasData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlasOverlap

/-! # The actual rectangular overlap accepts the original nonlinear chart atlas -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.AtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateNativeDescentGate
open PolynomialRealizations.SheafPolynomialQuadraticExamples

/-- Use the recovered native diagram to test Proposition 7.9 descent by overlap products in both
atlas variants. -/
private theorem matrix_iff (altered : Bool) :
    (∀ e s, (explicitData altered).matrixOverlap e s) ↔ (onCharts altered).native.Laws := by
  let A := explicitData altered
  have same := explicitData_native altered
  constructor
  · intro matrix
    have laws := A.nativeLaws (fun e => (A.matrixOverlap_iff_mixedCompatible e).1 (matrix e))
    exact same ▸ laws
  · intro laws e
    have source : A.nativeDiagram.Laws := same.symm ▸ laws
    exact (A.matrixOverlap_iff_mixedCompatible e).2 (source.edge e)

/-- The original independent nonlinear matrix charts assemble to an
actual global Execution of the original named quotient. -/
noncomputable def twoThreeMatrixExecution : spec.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics base) :=
  (explicitData false).executionOfMatrices ((matrix_iff false).2 onCharts_positive_laws)

/-- The same matrix overlap test fails after changing the mixed state map
on only the second actual chart, even though its two local paths agree. -/
theorem twoThreeMatrixOverlap_rejects_altered : ¬ ∀ e s, (explicitData true).matrixOverlap e s :=
  fun h => onCharts_negative_not_laws ((matrix_iff true).1 h)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.AtlasExample
