import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedResidualHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignMatrixRecovery

/-! # A nonlinear coefficient solution with a nonidentity translation

## Implementation notes

Use the entire comparison on the two original charts, including
its action on paths and its translation.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the residual test of Definition 8.5. A single object admits a nonidentity translation
loop even when both actions on names agree. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩
local notation "H" => independentMarkedGroupoid index (readRecordedCandidate decl)

/-- The D(2) and D(3) comparison of Theorem 8.6 solves the
coefficient equations without losing the nonidentity loop. -/
theorem twoSign_residualSwap :
    letI := H
    ∃ G : RecordedResidualHom index decl item item,
      recordedResidualHomEquiv index decl item item G = twoSignPermutation ∧
        G.1 ≠ 𝟙 star := by
  letI := H
  let K := recordedResidualEquiv index decl item item
  let G := K.symm twoSignSwapMatrices
  have h : K G = twoSignSwapMatrices := K.apply_symm_apply _
  refine ⟨G, ?_, ?_⟩
  · exact (congrArg (recordedMatrixHomEquiv index decl item item) h).trans twoSignSwap_recovers
  · intro e
    exact twoSignSwap_nonidentity ((congrArg Sigma.fst h).symm.trans e)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
