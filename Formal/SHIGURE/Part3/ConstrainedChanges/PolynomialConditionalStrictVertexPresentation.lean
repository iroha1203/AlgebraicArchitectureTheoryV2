import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointAt
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # Strict presentation at a chosen vertex of an edge

## Implementation notes

Use the fixed-endpoint equality on the full independent locus.
The change of display is made in the expanded record, while the
original diagram keeps its given identification.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
  (J : OriginalDiagramIndex P S same) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

open RealizationFamilies

local notation "G" => independentLawfulGroupoid J T
local notation "D" => TotalCategory (sheafPolynomialDiagramSemantics T.left)
local notation "gate" => markedAtlasLocus J decl

open CategoryTheory.Limits

variable (edge : S.Edge) (side : EndpointChoice) (a : ModelGroupoid
    (TotalCategory (sheafPolynomialDiagramSemantics T.left)))

local notation "Φ" => gatedIndependentIndexedEdge J T gate edge
local notation "F" => originalEndpointAt J decl (markedIndexedEndpointVertex edge side)

/-- The two-stage presentation of Corollary 8.9 over the independent
vertex used in the supported restriction, for either endpoint. -/
def strictVertexPresentation :
    letI := G
    StrictEndpointFiber (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ side.functor D) a ≌
      EndpointFiber F a := by
  letI := G
  rw [originalEndpointAt_edge]
  exact strictEndpointPresentation Φ side a

/-- Recover the strict expanded display at the chosen vertex,
pulling the evaluation back along its full identification. -/
def strictVertexSolutions {Z : Type*} :
    letI := G
    ∀ (ev : EndpointFiber F a ⥤ Discrete Z) (V : Set Z),
      EvaluatedFiber ((strictVertexPresentation J decl edge side a).functor ⋙ ev) V ≌
        EvaluatedFiber ev V := by
  letI := G
  intro ev V
  exact evaluatedPresentation (strictVertexPresentation J decl edge side a) ev V

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
