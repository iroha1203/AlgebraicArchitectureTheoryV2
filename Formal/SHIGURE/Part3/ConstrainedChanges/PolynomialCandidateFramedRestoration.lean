import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNormalForm
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLiftRecordedObjects

/-! # Restoration by the specified local polynomial words

## Implementation notes

Use the actual quotation on objects and the fully faithful
normal form functor to read back all matrix comparisons.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => framedNormalEquivalence J decl

/-- Theorem 8.6. The restoration functor uses the specified
local expressions at every candidate, with all translation arrows. -/
def framedRestoration :
    letI := M
    (Σ i, RecordedCandidate decl i) ⥤ FramedSyntax J decl :=
  letI := M
  liftRecordedObjects N (𝟭 _) (framedSyntaxQuote J decl)
    (fun X => eqToIso (framedSyntaxQuote_obj J decl X))

/-- Theorem 8.6. Reading out the finite expressions restores
the whole record. The components come from equality of arrays. -/
def framedRestorationIso :
    letI := M
    framedRestoration J decl ⋙ (N).functor ≅ 𝟭 _ :=
  letI := M
  liftRecordedObjectsIso N (𝟭 _) (framedSyntaxQuote J decl)
    (fun X => eqToIso (framedSyntaxQuote_obj J decl X))

/-- Theorem 8.6. Every chart, fixed mark and unit inverse
is retained by the specified syntax restoration. -/
theorem framedRestoration_obj (X : Σ i, RecordedCandidate decl i) :
    letI := M
    (N).functor.obj ((framedRestoration J decl).obj X) = X :=
  framedSyntaxQuote_obj J decl X

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
