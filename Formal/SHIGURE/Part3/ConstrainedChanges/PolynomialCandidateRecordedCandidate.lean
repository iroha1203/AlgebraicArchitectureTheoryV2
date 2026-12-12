import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReadMarkedLift
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCandidateAdmission

/-! # Objects of the marked presentation and their original locus

## Implementation notes

The source objects carry explicit arrays and all specified inverse
entries. The target condition uses only the independent semantic tests.
At this stage arrows on the source are the marked comparisons between
evaluations, prior to their local matrix description.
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

/-- For Theorem 8.6 a chart presentation of Definition 8.5 carries all
of its inverse entries, indexed by the same chosen affine cover. -/
abbrev RecordedCandidate (i : I) :=
  Σ C : MarkedAffineCandidate (P i) T, C.Records (decl i)

/-- The object map in Theorem 8.6 descends just the given local arrays
and their overlaps, independently of the proof of the extra conditions. -/
def readRecordedCandidate (i : I) (C : RecordedCandidate decl i) :=
  C.1.evaluate

/-- In Definition 8.5 the locus is tested on the independent family.
No comparison to a candidate is part of the admission hypothesis. -/
def markedAtlasLocus :
    @ObjectProperty (Σ i, {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations})
      (G).toCategory.toCategoryStruct :=
  fun X => X.2.val.admitsMarkedAtlas (decl X.1)

/-- For Theorem 8.6, the records supply the original locus condition
on the evaluation without a chosen global trivialization. -/
theorem recordedCandidate_in_locus :
    letI := independentMarkedGroupoid J (readRecordedCandidate decl)
    letI := G
    ∀ X, markedAtlasLocus J decl ((readMarkedFunctor J (readRecordedCandidate decl)).obj X) :=
  fun X => X.2.1.evaluate_admits (decl X.1) X.2.2

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
