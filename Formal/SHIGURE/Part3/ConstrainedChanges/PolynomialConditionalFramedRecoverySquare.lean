import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalCandidateEvaluatedTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointRecovery

/-! # Naturality of recovery on the actual conditional fibers

## Implementation notes

Only the evaluation on original records and its given value
square are inputs. The candidate square is induced from the
coefficient action and the chosen endpoint identification.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
variable (edge : S.Edge) (side : EndpointChoice)
local notation "edgeT" => gatedIndependentIndexedEdge J T (markedAtlasLocus J decl) edge
local notation "edgeU" => gatedIndependentIndexedEdge J U (markedAtlasLocus J pulled) edge

local notation "src" => (edgeT ⋙ EndpointChoice.functor side (TotalCategory (sheafPolynomialDiagramSemantics T.left)))
local notation "dst" => (edgeU ⋙ EndpointChoice.functor side (TotalCategory (sheafPolynomialDiagramSemantics U.left)))
local notation "K" => framedReindex J f decl
local notation "L" => coefficientLocus J f decl
local notation "B" => Functor.core (nativePolynomialPullback f.left)
local notation "eT" => framedSyntaxEquivalence J decl
local notation "eU" => framedSyntaxEquivalence J pulled
local notation "cmp" => framedLocusSquare J f decl
local notation "ep" => locusEndpointSquare J f decl edge side

variable (a : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left)))
  (b : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics U.left)))

/-- Corollary 8.9. Evaluation of the generated syntax commutes
with coefficient change on the whole fiber of (8.1), including
the original identification and the allowed value witness. -/
def framedRecoverySquare {Z W : Type*} (δ : (nativePolynomialPullback f.left).core.obj a ≅ b)
    (q : Z → W) (V : Set Z) (V' : Set W) (allowed : ∀ z, z ∈ V → q z ∈ V') :
    letI := G
    letI := H
    ∀ (E : EndpointFiber src a ⥤ Discrete Z) (E' : EndpointFiber dst b ⥤ Discrete W)
      (nat : endpointFiberMap L B ep a b δ ⋙ E' ≅ E ⋙ Discrete.functor (fun z : Z => Discrete.mk (q z))),
    let c := candidateEndpointTransportCell eT eU K L B src dst cmp ep
    let w := candidateTransportEvaluation eT eU K L B src dst cmp ep a b δ E E' q nat
    conditionalFiberMap K B c a b δ q V V' allowed
        (candidateEndpointComparison eT src a ⋙ E) (candidateEndpointComparison eU dst b ⋙ E') w ⋙
      (framedEndpointRecovery J U pulled edge side b E' V').functor ≅
      (framedEndpointRecovery J T decl edge side a E V).functor ⋙
        conditionalFiberMap L B ep a b δ q V V' allowed E E' nat := by
  letI := G
  letI := H
  intro E E' nat
  exact candidateConditionalComparison_transport eT eU K L B src dst cmp ep a b δ E E' q nat V V' allowed

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
