import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCandidateEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitMarkedConditions

/-! # Reading the source tests for a change of coefficients

## Implementation notes

Read the chosen chart before forming a family of candidates indexed
by translations. Only the extra conditions use the inverse record.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (C : MarkedAffineCandidate P T)

/-- The frames on the original arrays of Theorem 8.6 are fixed
by the evaluation counit, before choosing any inverse equivalence. -/
def recordedTests (r : C.U.I₀) : C.evaluate.val.OriginalAffineTest (C.U.f r) :=
  C.D.evaluationTest (T := T) (U := C.U) C.overlap C.arrays C.fixed C.common C.sections r

/-- The inverse records give the extra conditions of Definition 8.5
on exactly these tests. -/
theorem recordedTests_valid (decl : OriginalExtraCoordinates P T) (records : C.Records decl) (r : C.U.I₀) :
    C.evaluate.val.HasOriginalExtrasOn decl (C.recordedTests r) :=
  (C.D.evaluationTest_valid_iff (T := T) (U := C.U) C.overlap C.arrays C.fixed
    C.common C.sections decl r).mpr ⟨records r⟩

/-- Theorem 8.6 reads exactly the source data before the base change. -/
theorem recordedTests_data (r : C.U.I₀) :
    OriginalAffineTest.readout C.evaluate.val (C.recordedTests r) = (C.D.core r).data :=
  C.D.evaluationTest_data (T := T) (U := C.U) C.overlap C.arrays C.fixed C.common C.sections r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
