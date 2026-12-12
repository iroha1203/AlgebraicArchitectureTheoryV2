import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointRecovery

/-! # The strict expanded endpoint of the real syntax comparison

## Implementation notes

Retain the admission witness of the independent object.
The selected endpoint becomes literal after passing to
the expanded presentation of Construction 8.8.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k)))
    (decl : ∀ i, PolynomialCandidateIndependent.IndependentMarkedDiagram.OriginalExtraCoordinates (P i) T)
    (edge : S.Edge) (side : EndpointChoice)
    (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left)))

local notation "gate" => markedAtlasLocus J decl
local notation "ev" => framedSyntaxEquivalence J decl
local notation "edgeMap" => gatedIndependentIndexedEdge J T gate edge

/-- Corollary 8.9. The same syntax solutions also present
the strict expanded fiber with its pulled evaluation. -/
def framedStrictRecovery {Z : Type*} :
    letI := independentLawfulGroupoid J T
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z),
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V ≌
      EvaluatedFiber ((strictEndpointPresentation edgeMap side fixed).functor ⋙ E) V := by
  letI := independentLawfulGroupoid J T
  intro E V
  exact (framedEndpointRecovery J T decl edge side fixed E V).trans
    (evaluatedPresentation (strictEndpointPresentation edgeMap side fixed) E V).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
