import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativeData

/-! # The original vertex in the given path quotient -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative

open CategoryTheory AlgebraicGeometry
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateIndexedExecution

/-- Read an original vertex in the quotient of the presentation's path category. -/
private abbrev indexedExecutionVertex (Q : FiniteDiagramPresentation) (v : Q.Vertex) :
    Q.Execution :=
  (@CategoryTheory.Quotient.functor (Paths Q.Vertex) (@Paths.categoryPaths Q.Vertex Q.quiver)
    Q.NamedRelation).obj v

/-- Vertex for the fixed mark test of Theorem 8.6. Passing the sole vertex to the execution quotient
locates the component of the pulled comparison. -/
abbrev selectedVertex : markedSpec.shape.Execution :=
  indexedExecutionVertex markedSpec.shape (show markedSpec.shape.Vertex from ())

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative
