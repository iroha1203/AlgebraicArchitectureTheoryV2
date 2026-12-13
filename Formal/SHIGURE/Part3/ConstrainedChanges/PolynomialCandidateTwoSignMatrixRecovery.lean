import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignSwapMatrices
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixEvaluation

/-! # The actual permutation survives whole matrix evaluation

## Implementation notes

For Theorem 8.6 the positive integral test witnesses the full Hom
bijection and the distinct index arrow on the admitted object.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the recovery test of Theorem 8.6. The endomorphisms of one translation object test
whether the matrix correspondence recovers the permutation label. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩
/-- The nonidentity loop of the translation group in this test of Theorem 8.6. -/
private abbrev swap : star ⟶ star := Equiv.swap false true
local notation "H" => independentMarkedGroupoid index (readRecordedCandidate decl)

/-- For Theorem 8.6 the GL family on the integral object returns the
original comparison, including the entire action on the path quotient. -/
theorem twoSignSwap_recovers :
    letI := H
    recordedMatrixHomEquiv index decl item item twoSignSwapMatrices = twoSignPermutation := by
  letI := H
  exact (recordedMatrixHomEquiv index decl item item).apply_symm_apply twoSignPermutation

/-- In Definition 8.5 discarding the index would lose this arrow
even though its action on all original columns is the identity. -/
theorem twoSignSwap_nonidentity : twoSignSwapMatrices.1 ≠ 𝟙 star := by
  letI := H
  intro h
  have e : swap = 𝟙 star := (congrArg (fun f : item ⟶ item => f.val.index) twoSignSwap_recovers).symm.trans
    ((recordedMatrixHomEquiv_index index decl item item twoSignSwapMatrices).trans h)
  have value := congrArg (fun f : star ⟶ star => (show Equiv.Perm Bool from f) false) e
  change true = false at value
  cases value

/-- The actual arrow on the independent locus of Definition 8.5
retains the nonidentity index after Theorem 8.6's two evaluations. -/
theorem twoSignLocus_swap_nonidentity :
    letI := independentMarkedGroupoid index
      (fun _ (A : {B : IndependentMarkedDiagram twoSignSpec integral // B.OriginalRelations}) => A)
    letI := recordedMatrixGroupoid index decl
    ((recordedMatrixLocusEquivalence index decl).functor.map
      (show item ⟶ item from twoSignSwapMatrices)).hom.val.index ≠ 𝟙 star := by
  intro h
  exact twoSignSwap_nonidentity
    ((recordedMatrixLocus_index index decl item item twoSignSwapMatrices).symm.trans h)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
