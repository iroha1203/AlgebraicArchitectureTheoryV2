import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedBases
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSwap

/-! # Retained matrices of a nonidentity translation

## Implementation notes

In the two-chart integer model the permutation is invisible on all
columns. Compare its matrix in the original pair of frames and
retain its actual translation, even where those frames differ.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open RealizationFamilies AlgebraicGeometry CategoryTheory PolynomialRealizations DeclarationContext
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals PolynomialCandidateNativePins

/-- The translation group acts trivially on the names of the integral model. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The common endpoint of the two loops in Definition 8.5. -/
private abbrev star : Index := SingleObj.star _
/-- Constant translation data for the integral example of Theorem 8.6. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Declaration for the matrix test of Theorem 8.6. Keeping the positive section on both charts lets
the swap act over a common parameter choice. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Test object for Theorem 8.6. Pairing the two local arrays with the unique index makes the swap
matrices available for inspection after restriction. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩

local notation "U0" => (fun v => full (diagramPresentation twoSignSpec v))
local notation "t0" => defaultDiagramPathTrees twoSignSpec
local notation "closed0" => allNames_closed twoSignSpec t0
local notation "keep" => (fun _ _ _ => True.intro)
local notation "supp" => (fun _ _ {_} _ => allNames_retained twoSignSpec _)
local notation "input0" => constantIndexedContextInput twoSignSpec Index t0 U0 closed0

local notation "K0" => indexedContextOriginalDiagramIndex
    (fun _ : Index => twoSignSpec) (PolynomialDiagramSpec.shape twoSignSpec) (fun _ => rfl) index
    (fun _ => U0) (fun _ => t0) (fun _ => closed0) keep keep keep supp supp input0
local notation "decl0" => restrictedDeclarations (P := fun _ : Index => twoSignSpec)
    (fun _ => U0) (fun _ => t0) (fun _ => closed0) keep keep keep supp supp decl
local notation "obj0" => restrictedRecordedFamily (P := fun _ : Index => twoSignSpec)
    (fun _ => U0) (fun _ => t0) (fun _ => closed0) keep keep keep supp supp decl item
local notation "arrow0" => restrictedRecordedArrow
    (fun _ => U0) (fun _ => t0) (fun _ => closed0) keep keep keep supp supp index input0
    decl item item twoSignSwapMatrices

/-- Theorem 8.6. Every matrix of the actual swap of Definition 8.5
is recovered in genuine bases on the comparison cover. Its index
remains nonidentity even in the full context of Construction 7.5. -/
theorem twoSign_restrictedEntry (z : twoSignSpec.shape.Vertex)
    (r : (item.2.1.comparisonCover item.2.1).I₀)
    (s : (twoSignSpec.signature z).SortType) :
    let R := item.2.1.comparisonCover item.2.1
    let L := Marked.freeModuleSheaf (R.X r) (twoSignSpec.rank z s)
    (arrow0).1 ≠ 𝟙 star ∧ ∃ x y,
      (∀ B, map L ((nativePolynomialPullback (R.f r)).map
        (recordedVertexMap K0 decl0 z obj0 obj0 arrow0)) x = frameAction y B ↔
          B = recordedEntry index decl item item twoSignSwapMatrices z r s) ∧
      IsIso x.2 ∧ IsIso y.2 := by
  intro R L
  constructor
  · exact fun h => twoSignSwap_nonidentity
      ((restrictedRecorded_index (fun _ => U0) (fun _ => t0) (fun _ => closed0)
        keep keep keep supp supp index input0 decl item item twoSignSwapMatrices).symm.trans h)
  obtain ⟨x, y, _, _, hx, hy, act⟩ :=
    restrictedRecordedEntry_bases (fun _ => U0) (fun _ => t0) (fun _ => closed0)
      keep keep keep supp supp index input0 decl item item twoSignSwapMatrices z r s True.intro
  exact ⟨x, y, act, hx, hy⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
