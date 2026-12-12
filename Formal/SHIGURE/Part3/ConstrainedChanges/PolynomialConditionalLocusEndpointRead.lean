import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalReadSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocus

/-! # Endpoints as projections of the original execution

## Implementation notes

Read the selected generator's endpoints on the original path
quotient so that coefficient change can use the entire execution.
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

local notation "G" => independentLawfulGroupoid J T

variable (edge : S.Edge) (side : EndpointChoice)
local notation "edgeT" => gatedIndependentIndexedEdge J T (markedAtlasLocus J decl) edge

/-- Construction 8.8. Read either endpoint directly on the path
quotient, on objects as well as on the whole comparisons. -/
theorem locusEndpoint_read :
    letI := G
    let D := TotalCategory (sheafPolynomialDiagramSemantics T.left)
    let v := (Quotient.functor S.NamedRelation).obj (markedIndexedEndpointVertex edge side)
    edgeT ⋙ side.functor _ = (markedAtlasLocus J decl).ι ⋙ originalRead J ⋙
      CategoryTheory.Prod.snd I (Core (S.Execution ⥤ D)) ⋙ ((evaluation S.Execution D).obj v).core := by
  letI := G
  cases side <;> rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
