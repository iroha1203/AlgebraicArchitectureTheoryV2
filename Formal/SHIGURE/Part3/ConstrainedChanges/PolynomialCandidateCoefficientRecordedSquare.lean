import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedAtIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLiftRecordedObjects

/-! # The coefficient square of the recorded evaluation

## Implementation notes

Use the prescribed re-extraction over the changed affine cover.
The original comparison on marked diagrams uniquely determines
the new matrix arrow by full faithfulness at the new base.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J pulled
local notation "E" => recordedMatrixLocusEquivalence J decl
local notation "F" => recordedMatrixLocusEquivalence J pulled

/-- For any coefficient map of Theorem 8.6 re-extract the arrays on
the specified refinement and recover all new comparison matrices. -/
def coefficientRecorded :
    letI := M
    letI := N
    (Σ i, RecordedCandidate decl i) ⥤ (Σ i, RecordedCandidate pulled i) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact liftRecordedObjects F ((E).functor ⋙ coefficientLocus J f decl)
    (coefficientRecordedFamily f decl) (fun X => (coefficientRecordedAtIndex J f decl X).val)

/-- Theorem 8.6 for one arbitrary coefficient change. The comparison
between re-extraction and the independent pullback is natural on
the entire recorded matrix groupoid of Definition 8.5. -/
def coefficientRecordedSquare :
    letI := G
    letI := H
    letI := M
    letI := N
    coefficientRecorded J f decl ⋙ (F).functor ≅ (E).functor ⋙ coefficientLocus J f decl := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact liftRecordedObjectsIso F ((E).functor ⋙ coefficientLocus J f decl)
    (coefficientRecordedFamily f decl) (fun X => (coefficientRecordedAtIndex J f decl X).val)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
