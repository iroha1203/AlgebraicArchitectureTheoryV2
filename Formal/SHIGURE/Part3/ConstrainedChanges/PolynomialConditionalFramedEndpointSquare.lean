import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedLocusSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusEndpointSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalCandidateEndpointTransport

/-! # The original endpoint identification after coefficient change

## Implementation notes

The selected vertex square uses the same path execution as the
whole comparison, before the value condition is imposed.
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


/-- Corollary 8.9. The two endpoint recoveries commute with
arbitrary coefficient change and the prescribed identification. -/
def framedEndpointSquare (δ : (nativePolynomialPullback f.left).core.obj a ≅ b) :
    letI := G
    letI := H
    let c := candidateEndpointTransportCell eT eU K L B src dst cmp ep
    endpointFiberMap K B c a b δ ⋙ candidateEndpointComparison eU dst b ≅
      candidateEndpointComparison eT src a ⋙ endpointFiberMap L B ep a b δ := by
  letI := G
  letI := H
  exact candidateEndpointComparison_transport eT eU K L B src dst cmp ep a b δ

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
