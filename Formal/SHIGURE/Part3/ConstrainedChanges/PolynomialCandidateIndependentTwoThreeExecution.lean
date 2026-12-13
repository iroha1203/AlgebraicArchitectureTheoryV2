import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeExecutionIso

/-! # Recover the independently given nonlinear execution on the original D(2)/D(3) cover -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- Use the integral cover by D(2) and D(3) to test recovery of the nonlinear execution by
Proposition 7.9. -/
private abbrev twoThree := SheafPolynomialTwoThreeDescentExamples.localCover

/-- Restrict the independent nonlinear diagram to both principal opens for the execution round trip
of Theorem 8.6. -/
private noncomputable abbrev atlas := diagram.actualHomAtlas twoThree

/-- Use the given original relations to certify the two-chart atlas for the descent of Theorem 8.6.
-/
private theorem atlasLaws : atlas.Laws := diagram.actualHomAtlas_laws twoThree originalRelations

/-- The actual two-chart cover recovers the independently specified
original Execution, with its nonlinear operations, parallel named path
relation, and noninvertible original generator. -/
noncomputable def twoThree_executionRecovers :
    atlas.descendedDiagram atlasLaws ≅ diagram.originalExecution originalRelations :=
  diagram.actualHomAtlas_executionIso twoThree originalRelations

/-- The same actual descent restricts to the whole local named quotient
on each of its two original members. -/
noncomputable def twoThree_executionRestricts (r : twoThree.I₀) :
    atlas.descendedDiagram atlasLaws ⋙ nativePolynomialPullback (twoThree.f r) ≅ atlas.localDiagram atlasLaws r :=
  atlas.nativeDiagramRecovery atlasLaws r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
