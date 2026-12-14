import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedWordSolutionLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDetectedLoopAllowed
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignMarkedLoopRetained

/-! # The integral swap on evaluated and restricted syntax

## Implementation notes

Use one Boolean observation on the fixed independent record.
The loop with trivial endpoint action survives precisely for those
subsets which contain the observed value.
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
/-- Declaration for the word test of Corollary 8.9. Keeping the positive section fixed isolates
membership of true as the condition for detecting the restricted loop. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
local notation "U0" => (fun v => full (diagramPresentation twoSignSpec v))
local notation "t0" => defaultDiagramPathTrees twoSignSpec
local notation "closed0" => allNames_closed twoSignSpec t0
local notation "keep" => (fun _ _ _ => True.intro)
local notation "supp" => (fun _ _ {_} _ => allNames_retained twoSignSpec _)
local notation "input0" => constantIndexedContextInput twoSignSpec Index t0 U0 closed0

local notation "G" => independentLawfulGroupoid index integral
/-- Use both charts and the original equations of the integral model. -/
private abbrev signVertexRecord : IndependentLawfulObjects (P := fun _ : Index => twoSignSpec)
    integral star := ⟨twoSignDiagram, twoSignRelations⟩
local notation "Z" => signVertexRecord

local notation "K" => indexedContextOriginalDiagramIndex (fun _ : Index => twoSignSpec)
  twoSignSpec.shape (fun _ => rfl) index (fun _ => U0) (fun _ => t0) (fun _ => closed0)
    keep keep keep supp supp input0
local notation "H" => independentLawfulGroupoid K integral
local notation "e" => framedSyntaxEquivalence index decl
local notation "src" => supportedEndpointForget index decl Z ()
local notation "support" => constantFullEndpointSupport twoSignSpec Index t0 star ()
local notation "marked" => SupportedVertexEndpoint index decl Z ()
local notation "test" => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.const _) (Discrete.mk true)
local notation "allowed" => (fun _ i => i)
local notation "result" => retainedWordSolution (fun _ => U0) (fun _ => t0) (fun _ => closed0)
    keep keep keep supp supp index input0 decl Z () support

/-- Corollary 8.9. The full supported declaration change detects
the original swap on the restricted word precisely when the same
integral record passes the test in (8.1). -/
theorem signWordLoop_iff (V : Set Bool) :
    letI := G
    letI := H
    DetectsWordLoop (A := marked) e src test V
      (result id V V allowed test test (Iso.refl _)) signMarkedLoop ↔ true ∈ V := by
  letI := G
  letI := H
  constructor
  · intro h
    exact DetectsWordLoop.allowed (A := marked) e src test V _ signMarkedLoop h
  · intro ok
    exact retainedWordSolution_loop (fun _ => U0) (fun _ => t0) (fun _ => closed0)
      keep keep keep supp supp index input0 decl Z () support id V V allowed test test
      (Iso.refl _) signMarkedEndpoint signMarkedLoop signMarkedLoop_retained ok

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
