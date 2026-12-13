import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedSyntaxLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSwap

/-! # The swap on generated words in the full declaration context

## Implementation notes

Retaining all declarations still involves changing the types of
coordinates. Test the resulting functor on an invisible permutation.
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
/-- Declaration for the word test of Theorem 8.6. Keeping the positive section on both charts
permits full context restriction with the same parameter condition. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Input for the syntax test of Theorem 8.6. The indexed D(2) and D(3) arrays supply the endpoint
of the swap word before its coordinates are retyped. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩

local notation "U0" => (fun v => full (diagramPresentation twoSignSpec v))
local notation "t0" => defaultDiagramPathTrees twoSignSpec
local notation "closed0" => allNames_closed twoSignSpec t0
local notation "keep" => (fun _ _ _ => True.intro)
local notation "supp" => (fun _ _ {_} _ => allNames_retained twoSignSpec _)
local notation "input0" => constantIndexedContextInput twoSignSpec Index t0 U0 closed0

local notation "M" => recordedMatrixGroupoid index decl

/-- Theorem 8.6. Restriction to the full context retains
the nonidentity comparison word of Definition 8.5. -/
theorem twoSign_restrictedSyntax :
    letI := M
    (restrictedSyntax (fun _ => U0) (fun _ => t0) (fun _ => closed0)
      keep keep keep supp supp index input0 decl).map
        ((framedRestoration index decl).map (X := item) (Y := item) twoSignSwapMatrices) ≠ 𝟙 _ := by
  letI := M
  have hn := restrictedSyntax_nonidentity (fun _ => U0) (fun _ => t0) (fun _ => closed0)
    keep keep keep supp supp index input0 decl item twoSignSwapMatrices twoSignSwap_nonidentity
  intro e
  exact hn e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
