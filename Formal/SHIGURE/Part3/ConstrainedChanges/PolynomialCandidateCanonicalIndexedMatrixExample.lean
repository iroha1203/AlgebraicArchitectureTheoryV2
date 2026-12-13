import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedNativeHomExample

/-! # Literal matrix recovery for the original nonlinear nonidentity comparison

## Implementation notes

Recover the comparison from its actual matrix family, then evaluate the
matrix identity in the original marked groupoid. The two evaluated index
arrows are distinguished by the original permutation of `Bool`.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open PolynomialSupportedTerminals PolynomialCandidateIndexedExecution

/-- Use Boolean permutations as automorphisms of one translation to test matrix recovery with
nontrivial indices in Theorem 8.6. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Select the unique index object so that both matrix endomorphisms in the Theorem 8.6 example act
on one chart. -/
private abbrev star : Index := SingleObj.star (Equiv.Perm Bool)
/-- Keep the quadratic specification constant under the permutation group so only the index
distinguishes the arrows in the Theorem 8.6 test. -/
private abbrev index := constantOriginalDiagramIndex quadraticSpec Index
/-- Equip a quadratic instance of Definition 8.5 with its integral cover and pairwise data for the
matrix round trip. -/
private abbrev chart : IndexedChartObject (P := fun _ : Index => quadraticSpec) integralTest :=
  ⟨star, localCover, originalPairwise⟩
/-- Specialize the Hom equivalence of Theorem 8.6 to the quadratic chart to extract and reevaluate
the swap matrices. -/
private abbrev readMatrices := canonicalIndexedMarkedHomEquiv index integralTest chart chart

/-- Recover the full literal original GL family of the audited nonlinear
whole comparison, including every generator and all actual named marks. -/
def originalQuadraticIndexedSwap_matrices := readMatrices.symm originalQuadraticIndexedSwap

/-- Evaluating the same literal original chart matrices recovers the whole
nonidentity-indexed comparison and its native component. -/
theorem originalQuadraticIndexedSwap_matrix_roundtrip :
    readMatrices originalQuadraticIndexedSwap_matrices = originalQuadraticIndexedSwap :=
  readMatrices.apply_symm_apply originalQuadraticIndexedSwap

/-- Use the identity of the original marked groupoid to detect the index of the evaluated matrix
identity in Theorem 8.6. -/
private def nativeIdentity : NativeMarkedHom index integralTest chart chart := by
  letI := originalMarkedGroupoid index integralTest
  exact 𝟙 chart

/-- The actual original index distinguishes the matrix arrow from the
identity in the same chart groupoid. -/
theorem originalQuadraticIndexedSwap_matrix_ne_identity :
    letI := canonicalIndexedMatrixGroupoid index integralTest
    (originalQuadraticIndexedSwap_matrices : chart ⟶ chart) ≠ 𝟙 chart := by
  letI := canonicalIndexedMatrixGroupoid index integralTest
  intro same
  have atIndex : (readMatrices originalQuadraticIndexedSwap_matrices).val.index =
      (readMatrices (𝟙 chart : chart ⟶ chart)).val.index :=
    congrArg (fun z : chart ⟶ chart => (readMatrices z).val.index) same
  have origin : readMatrices (𝟙 chart : chart ⟶ chart) = nativeIdentity :=
    readMatrices.apply_symm_apply nativeIdentity
  rw [originalQuadraticIndexedSwap_matrix_roundtrip, origin] at atIndex
  have originalIndex : originalQuadraticIndexedSwap.val.index = 𝟙 star := atIndex
  apply originalQuadraticIndexedSwap_readout_nonidentity
  simpa only [originalQuadraticIndexedSwap_roundtrip] using originalIndex

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
