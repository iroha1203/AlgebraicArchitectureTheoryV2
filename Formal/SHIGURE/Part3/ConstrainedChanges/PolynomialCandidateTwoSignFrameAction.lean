import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignMatrixRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedEntryProduct

/-! # A nonidentity comparison acting trivially on every local frame

## Implementation notes

In the integral model the permutation of the translation index fixes
the full execution. Test the actual matrix action over every scheme.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the frame test of Theorem 8.6. A single translation object admits a permutation whose
action on all local frames can be tested against the identity. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩

local notation "M" => recordedMatrixGroupoid index decl
local notation "H" => independentMarkedGroupoid index (readRecordedCandidate decl)

open PolynomialCandidateNativePins

/-- In Theorem 8.6 the two-chart integer permutation fixes every
frame on every test scheme and still has a nonidentity index. -/
theorem twoSignSwap_frame {Y : Scheme} (q : Y ⟶ integral.left)
    (v : twoSignSpec.shape.Vertex) (n : ℕ) :
    letI := M
    let V := recordedAt index decl q v
    let L := Marked.freeModuleSheaf Y n
    twoSignSwapMatrices.1 ≠ 𝟙 star ∧
      ∀ p : Points L (V.obj item),
        map L (V.map (show item ⟶ item from twoSignSwapMatrices)) p = frameAction p 1 := by
  letI := M
  intro V L
  refine ⟨twoSignSwap_nonidentity, ?_⟩
  intro p
  have arrow : V.map (show item ⟶ item from twoSignSwapMatrices) = 𝟙 (V.obj item) := by
    letI := H
    let read := fun f : item ⟶ item => (nativePolynomialPullback q).map
      (f.val.whole.hom.app ((Quotient.functor twoSignSpec.shape.NamedRelation).obj v))
    exact (congrArg read twoSignSwap_recovers).trans ((nativePolynomialPullback q).map_id _)
  rw [arrow, PolynomialCandidateNativePins.map_id, frameAction_one]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
