import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalRecordedTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidateEquivalence

/-! # Re-extracting the arrays on the refined inverse image

## Implementation notes

The original chart is the counit test on the given arrays.
Use the chosen refinement on each changed base so that the new
coefficients refer to the original chart and its actual leg.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T U : Over (Spec (.of k))}
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (i : I) (X : RecordedCandidate decl i)

local notation "C" => Sigma.fst X
local notation "A" => Subtype.val (MarkedAffineCandidate.evaluate C)
local notation "law" => Subtype.property (MarkedAffineCandidate.evaluate C)
local notation "pulled" => (fun j => OriginalExtraCoordinates.pullback f (decl j))

/-- Re-extract the object of Theorem 8.6 on the actual affine
refinement, keeping its translation label and all inverse entries. -/
def coefficientRecordedObject : RecordedCandidate pulled i :=
  let B := (A).pullback f
  let lawB := (A).pullbackOriginalRelations f law
  let V := actualAffineTestCover (C).U f.left
  let tests := (A).changedTests f (C).U (C).recordedTests
  let valid := (A).changedTests_valid f (decl i) (C).U (C).recordedTests
    ((C).recordedTests_valid (decl i) X.2)
  ⟨B.extractMarkedCandidate lawB V tests,
    B.extractMarkedRecords lawB V tests ((decl i).pullback f) valid⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
