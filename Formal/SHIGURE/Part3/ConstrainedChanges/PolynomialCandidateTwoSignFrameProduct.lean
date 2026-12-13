import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignFrameAction

/-! # A product on the D(2), D(3) comparison charts

## Implementation notes

The input and output frames may differ even for the same object.
Use the original source frame again as the intermediate frame.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the product test of Theorem 8.6. Using the same object at both ends lets the swap
compose with itself through a chosen intermediate frame. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩

local notation "M" => recordedMatrixGroupoid index decl
local notation "R" => MarkedAffineCandidate.comparisonCover (Sigma.fst twoSignRecorded) (Sigma.fst twoSignRecorded)

open PolynomialCandidateNativePins

/-- In the integral example of Theorem 8.6 the first swap has matrix
one in the repeated source basis. The second reads the entire
transition to the target frame. The product retains that transition. -/
theorem twoSignSwap_product (z : twoSignSpec.shape.Vertex) (r : (R).I₀)
    (s : (twoSignSpec.signature z).SortType) :
    letI := M
    let f : item ⟶ item := twoSignSwapMatrices
    let h := (show item ⟶ item from f) ≫ (show item ⟶ item from f)
    let V := recordedAt index decl ((R).f r) z
    let L := Marked.freeModuleSheaf ((R).X r) (twoSignSpec.rank z s)
    let p := recordedSource index decl item item z r s
    ∃ K : Matrix.GeneralLinearGroup (Fin (twoSignSpec.rank z s)) Γ((R).X r, ⊤),
      map L (V.map f) p = frameAction (recordedTarget index decl item item h z r s) K ∧
      recordedEntry index decl item item h z r s = K * 1 := by
  letI := M
  intro f h V L p
  have one := (twoSignSwap_frame ((R).f r) z (twoSignSpec.rank z s)).2 p
  have label := congrArg Sigma.fst one
  have hp := recordedSource_isIso index decl item item z r s
  obtain ⟨G, K, left, right, prod⟩ := recordedEntry_product index decl item item z r s
    item f f p hp label
  have first : G = 1 := frameAction_injective p hp (left.symm.trans one)
  rw [first] at prod
  exact ⟨K, right, prod⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
