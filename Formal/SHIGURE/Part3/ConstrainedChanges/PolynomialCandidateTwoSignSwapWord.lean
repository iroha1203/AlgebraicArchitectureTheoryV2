import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedWordSolutions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateResidualSwap

/-! # The nonidentity loop as a comparison word

## Implementation notes

The labelled permutation of the nonlinear integral example
survives the quotient by the matrix word relations.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the word quotient of Theorem 8.6. A nonidentity permutation at the sole object tests
whether the matrix relations preserve the translation label. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩
local notation "H" => independentMarkedGroupoid index (readRecordedCandidate decl)

/-- Theorem 8.6. At the quoted two-chart object every solution
of the comparison equations is represented by a unique word class. -/
def twoSign_wordSolutions :
    let x := framedSyntaxQuote index decl item
    (x ⟶ x) ≃ RecordedResidualHom index decl item item := by
  letI := recordedMatrixGroupoid index decl
  let x := framedSyntaxQuote index decl item
  exact (framedWordSolutions index decl x x).trans (Equiv.cast
    (congrArg (fun D => RecordedResidualHom index decl D D)
      (framedSyntaxQuote_obj index decl item)))

/-- Theorem 8.6. The word representing the actual permutation
keeps the nonidentity index even though it fixes the columns. -/
theorem twoSign_swapWord :
    letI := H
    let x := framedSyntaxQuote index decl item
    ∃ f : x ⟶ x, recordedResidualHomEquiv index decl item item
      (twoSign_wordSolutions f) = twoSignPermutation ∧
      (twoSign_wordSolutions f).1 ≠ 𝟙 star := by
  letI := H
  obtain ⟨G, h, e⟩ := twoSign_residualSwap
  refine ⟨twoSign_wordSolutions.symm G, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact ⟨h, e⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
