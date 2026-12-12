import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidate
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEvaluatedMarkedIso

/-! # Every admitted object comes from a recorded candidate

## Implementation notes

Read an original admissible presentation and use that cover for the
extraction. The comparison is the whole marked arrow at the original
index, not just an isomorphism of the unmarked vertex models.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

/-- The independent objects of Definition 8.5 before the extra locus. -/
private abbrev native (i : I) (A : {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations}) := A

local notation "G" => independentMarkedGroupoid J (native (P := P) (T := T))

local notation "H" => independentMarkedGroupoid J (readRecordedCandidate decl)

/-- In Theorem 8.6 each independent object satisfying Definition 8.5
yields an explicit candidate with inverse entries and a marked comparison. -/
theorem recordedCandidate_reaches :
    letI := H
    letI := G
    ∀ Y, markedAtlasLocus J decl Y →
      ∃ X, Nonempty ((readMarkedFunctor J (readRecordedCandidate decl)).obj X ≅ Y) := by
  letI := H
  letI := G
  rintro ⟨i, A, law⟩ ⟨U, tests, valid⟩
  exact ⟨⟨i, A.extractMarkedCandidate law U tests,
    A.extractMarkedRecords law U tests (decl i) valid⟩,
    ⟨(evaluatedMarkedIso J i A law U tests).val⟩⟩

/-- Theorem 8.6 on objects with the original semantic comparisons of
Definition 8.5. This step precedes the matrix description of the Homs. -/
def recordedCandidateEquivalence :
    letI := H
    letI := G
    (Σ i, RecordedCandidate decl i) ≌ (markedAtlasLocus J decl).FullSubcategory := by
  letI := H
  letI := G
  let R := readMarkedFunctor J (readRecordedCandidate decl)
  let F := (markedAtlasLocus J decl).lift R (recordedCandidate_in_locus J decl)
  letI : F.IsEquivalence := readMarkedLift_isEquivalence J (readRecordedCandidate decl)
    (markedAtlasLocus J decl) (recordedCandidate_in_locus J decl) (recordedCandidate_reaches J decl)
  exact F.asEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
