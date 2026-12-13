import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignLocus

/-! # A nontrivial translation in the actual matrix Hom

## Implementation notes

The two-chart integral object carries the unit record of 3 − 2X.
The index action is constant, so even all the underlying columns
do not determine the translation. Theorem 8.6 keeps both pieces.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the matrix test of Definition 8.5. The automorphisms of a single object distinguish
comparisons with identical actions on all columns. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩
/-- Use the same evaluated diagrams as the semantic comparison in Theorem 8.6. -/
private abbrev rows := ofIndependentDiagrams (alignment := fun _ : Index => rfl) (readRecordedCandidate decl)
/-- The nonidentity loop of the translation group in this test of Theorem 8.6. -/
private abbrev swap : star ⟶ star := Equiv.swap false true
local notation "H" => independentMarkedGroupoid index (readRecordedCandidate decl)

/-- The marked semantic comparison for Theorem 8.6 fixes all columns
and uses the nonidentity permutation of the constant index action. -/
def twoSignPermutation :
    letI := H
    item ⟶ item := by
  letI := H
  let original := Comparison.refl (N := rows) (T := index.theory) item
  exact ⟨⟨swap, original.whole, original.vertex_base⟩,
    PreservesNamedPins.refl (N := rows) (T := index.theory)
      (marks := independentNamedPins index (readRecordedCandidate decl)) item⟩

/-- Read this original comparison back into concrete GL families on
the common refinement, including the pin tests of Theorem 8.6. -/
def twoSignSwapMatrices : RecordedMatrixHom index decl item item :=
  letI := H
  (recordedMatrixHomEquiv index decl item item).symm twoSignPermutation

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
