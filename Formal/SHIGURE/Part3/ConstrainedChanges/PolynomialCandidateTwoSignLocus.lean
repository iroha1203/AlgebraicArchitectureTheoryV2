import Mathlib.CategoryTheory.SingleObj
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidateEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignObstruction

/-! # The effective comparison inside the integral prescribed locus

## Implementation notes

Apply the intermediate equivalence of Theorem 8.6 to the original
integral diagram with its unit records. For the opposite prescription
the same independent object is excluded before any extraction.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies PolynomialRealizations MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open RealizationFamilies.Quotient IndependentMarkedDiagram
open AtlasExample (charts)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- Keep translation loops for the test of Definition 8.5 on one theory. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The integral object is at the only index in this test of Theorem 8.6. -/
private abbrev star : Index := SingleObj.star _
/-- The original actions on theories and names in Definition 8.5 are constant here. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The fixed global section in Definition 8.5 is independent of the translation. -/
private abbrev decl (negative : Bool) (_ : Index) := twoSignDeclaration negative
/-- The original independent object of Definition 8.5 is common to both tests. -/
private abbrev item : Σ _ : Index, {A : IndependentMarkedDiagram twoSignSpec integral // A.OriginalRelations} :=
  ⟨star, twoSignDiagram, twoSignRelations⟩

/-- Extraction for Theorem 8.6 supplies the arrays and the two actual
inverse records from the original integral frames. -/
def twoSignRecorded : RecordedCandidate (decl false) star :=
  ⟨twoSignDiagram.extractMarkedCandidate twoSignRelations charts twoSignCharts,
    twoSignDiagram.extractMarkedRecords twoSignRelations charts twoSignCharts (twoSignDeclaration false) twoSignValid⟩

/-- For Definition 8.5 the original object belongs to the positive
locus independently of any candidate. -/
theorem twoSign_in_locus : markedAtlasLocus index (decl false) item := twoSign_admits

/-- The other prescription in Definition 8.5 excludes that same object
even when the original translation group has nonidentity loops. -/
theorem twoSign_not_in_locus : ¬ markedAtlasLocus index (decl true) item := twoSign_rejects

/-- Theorem 8.6 yields a marked isomorphism inside the positive locus
after recovery by the inverse functor and evaluation of the result. -/
def twoSignCounit :=
  letI := independentMarkedGroupoid index (readRecordedCandidate (decl false))
  letI := independentMarkedGroupoid index (fun _ (A : {B : IndependentMarkedDiagram twoSignSpec integral // B.OriginalRelations}) => A)
  (recordedCandidateEquivalence index (decl false)).counitIso.app ⟨item, twoSign_in_locus⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
