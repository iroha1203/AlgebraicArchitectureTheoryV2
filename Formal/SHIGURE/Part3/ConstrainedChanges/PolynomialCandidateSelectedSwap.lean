import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAllNamesSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignMatrixRecovery

/-! # Restricting the translation loop on the two integral charts

## Implementation notes

The full declaration family retains the original comparison trees.
Its columns detect the state action but cannot detect the permutation
of the translation index in Definition 8.5.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations DeclarationContext
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals PolynomialCandidateNativePins

/-- The translation group acts trivially on the names of the integral model. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The common endpoint of the two loops in Definition 8.5. -/
private abbrev star : Index := SingleObj.star _
/-- Constant translation data for the integral example of Theorem 8.6. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Declaration for the restriction test of Theorem 8.6. The same positive section at every index
keeps the translation loop compatible with the chart conditions. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Indexed object for Theorem 8.6. The D(2) and D(3) arrays at the sole index supply the loop's
endpoint before evaluation and full context restriction. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩

local notation "U0" => (fun v => full (diagramPresentation twoSignSpec v))
local notation "t0" => defaultDiagramPathTrees twoSignSpec
local notation "closed0" => allNames_closed twoSignSpec t0
local notation "keep" => (fun _ _ _ => True.intro)
local notation "supp" => (fun _ _ {_} _ => allNames_retained twoSignSpec _)
local notation "input0" => constantIndexedContextInput twoSignSpec Index t0 U0 closed0
local notation "cut" => selectedComparison (i := star) (j := star) (T := integral)
  (fun _ => U0) (fun _ => t0) (fun _ => closed0) keep keep keep supp supp index input0
local notation "G" => independentLawfulGroupoid index integral
local notation "H" => independentMarkedGroupoid index (readRecordedCandidate decl)
local notation "M" => recordedMatrixGroupoid index decl

/-- Theorem 8.6. After evaluation and restriction to the full context of
Construction 7.5, the swap still differs from the identity in its index
even though it fixes every retained module column at every vertex. -/
theorem twoSign_selectedSwap :
    letI := G
    letI := M
    let f := ((recordedMatrixLocusEquivalence index decl).functor.map
      (show item ⟶ item from twoSignSwapMatrices)).hom.val
    let g := cut item.2.1.evaluate item.2.1.evaluate f
    g.index ≠ 𝟙 star ∧ ∀ (v : twoSignSpec.shape.Vertex) (L : integral.left.Modules),
      map L (g.whole.hom.app ((Quotient.functor twoSignSpec.shape.NamedRelation).obj v)) = id := by
  letI := G
  letI := M
  intro f g
  refine ⟨twoSignLocus_swap_nonidentity, ?_⟩
  intro v L
  funext x
  let D := item.2.1.evaluate
  apply indexedSheafColumns_injective (P := fun _ : Index => twoSignSpec)
    (same := fun _ => rfl) (i := star) (T := integral)
    (fun _ => U0) (fun _ => t0) (fun _ => closed0) keep keep keep supp supp D v L
  refine (selectedComparison_columns (i := star) (j := star) (T := integral)
    (fun _ => U0) (fun _ => t0) (fun _ => closed0) keep keep keep supp supp index input0
    D D v f L x).trans ?_
  let w := (Quotient.functor twoSignSpec.shape.NamedRelation).obj v
  have arrow : f.whole.hom.app w = 𝟙 _ := by
    letI := H
    exact congrArg (fun m : item ⟶ item => m.val.whole.hom.app w) twoSignSwap_recovers
  exact congrFun ((congrArg (PolynomialCandidateNativePins.map L) arrow).trans
    (PolynomialCandidateNativePins.map_id L _)) _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
