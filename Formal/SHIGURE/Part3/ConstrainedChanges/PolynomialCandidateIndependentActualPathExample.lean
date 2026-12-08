import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathFixture
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateParallelOriginalPathLaw

/-! # An independent original nonlinear diagram with a genuine named path relation -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- Both concrete generator images are the same primitive integral
collapse on the original labelled endpoints. -/
theorem originalGenerators_equal :
    diagram.originalEdges.map PolynomialCandidateNativeDescentGate.leftGenerator =
      diagram.originalEdges.map PolynomialCandidateNativeDescentGate.rightGenerator := rfl

/-- The original named relation holds on the independent native action. -/
theorem originalRelations : diagram.OriginalRelations :=
  PolynomialCandidateNativeDescentGate.namedParallelPaths_of_equal_generators
    diagram.originalEdges originalGenerators_equal

/-- Changing the state map on one member of the same actual D(2)/D(3)
descent test breaks the original compatibility. -/
theorem alteredLocalState_rejected : ¬ PolynomialCandidateNativeDescentGate.negative.Laws :=
  PolynomialCandidateNativeDescentGate.negative_not_laws

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
