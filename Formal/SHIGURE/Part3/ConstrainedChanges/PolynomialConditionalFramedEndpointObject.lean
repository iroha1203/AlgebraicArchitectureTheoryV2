import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointRecovery

/-! # The fixed identification and comparison readouts

## Implementation notes

Track the projections before any replacement of the endpoint.
This also identifies the arrow map with the original evaluation
on the particular comparison word in the syntax solution.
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

/-- Corollary 8.9. Recovery preserves the given endpoint
identification and the complete witness in the evaluation subset. -/
theorem framedEndpointRecovery_object {Z : Type*} :
    letI := independentLawfulGroupoid J T
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z)
      (x : EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V),
      let y := (framedEndpointRecovery J T decl edge side fixed E V).functor.obj x
      y.fst.fst = (ev).functor.obj x.fst.fst ∧ y.fst.iso = x.fst.iso ∧ y.snd = x.snd := by
  letI := independentLawfulGroupoid J T
  intro E V x y
  exact ⟨rfl, rfl, rfl⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
