import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignMarkedLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalConstantFullEndpointSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedEndpointFunctor

/-! # The swap survives the supported fixed-endpoint functor

## Implementation notes

Inspect the actual index after restricting the endpoint and
both components of the identification.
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
/-- Declaration for the restriction test of Corollary 8.9. Both charts prescribe one so the fixed
endpoint and its identification can be followed through the full context. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
local notation "U0" => (fun v => full (diagramPresentation twoSignSpec v))
local notation "t0" => defaultDiagramPathTrees twoSignSpec
local notation "closed0" => allNames_closed twoSignSpec t0
local notation "keep" => (fun _ _ _ => True.intro)
local notation "supp" => (fun _ _ {_} _ => allNames_retained twoSignSpec _)
local notation "input0" => constantIndexedContextInput twoSignSpec Index t0 U0 closed0

/-- Use both charts and the original equations of the integral model. -/
private abbrev signVertexRecord : IndependentLawfulObjects (P := fun _ : Index => twoSignSpec)
    integral star := ⟨twoSignDiagram, twoSignRelations⟩
local notation "Z" => signVertexRecord

local notation "R" => retainedEndpointFunctor (fun _ => U0) (fun _ => t0) (fun _ => closed0)
  keep keep keep supp supp index input0 decl Z ()
    (constantFullEndpointSupport twoSignSpec Index t0 star ())
local notation "K" => indexedContextOriginalDiagramIndex (fun _ : Index => twoSignSpec)
  twoSignSpec.shape (fun _ => rfl) index (fun _ => U0) (fun _ => t0) (fun _ => closed0)
    keep keep keep supp supp input0
local notation "H" => independentLawfulGroupoid K integral

/-- Corollary 8.9. Restriction to the full declaration family
preserves the hidden translation even in the fixed fiber. -/
theorem signMarkedLoop_retained :
    letI := H
    (R).map signMarkedLoop ≠ 𝟙 _ := by
  letI := H
  intro h
  let x := (R).obj signMarkedEndpoint
  have hi := congrArg (fun t : x ⟶ x =>
    (show Equiv.Perm Bool from t.fst.hom.val.index) false) h
  change true = false at hi
  cases hi

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
