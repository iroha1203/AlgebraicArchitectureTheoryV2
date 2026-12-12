import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalVertexTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusEndpointRead

/-! # Coefficient change at either endpoint of the original edge

## Implementation notes

Project the natural comparison on the entire execution to the
specified vertex. Restrict to the admitted diagrams only after
taking this comparison on the original category.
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

/-- Construction 8.8. The endpoint square on the actual marked
records, with the original bounded identification at each vertex. -/
def locusEndpointSquare :
    letI := G
    letI := H
    coefficientLocus J f decl ⋙ (edgeU ⋙ side.functor _) ≅
      (edgeT ⋙ side.functor _) ⋙ (nativePolynomialPullback f.left).core := by
  letI := G
  letI := H
  let v := (Quotient.functor S.NamedRelation).obj (markedIndexedEndpointVertex edge side)
  let cell := vertexTransport v (originalIndependentPullback J f)
    (nativePolynomialPullback f.left) (originalRead J) (originalRead J) (originalReadSquare J f)
  rw [locusEndpoint_read J pulled edge side, locusEndpoint_read J decl edge side]
  exact restrictVertexTransport (markedAtlasLocus J decl) (markedAtlasLocus J pulled)
    (originalIndependentPullback J f) (fun X => coefficientMarked_admits J f decl X.obj X.property)
    _ _ (nativePolynomialPullback f.left).core cell

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
