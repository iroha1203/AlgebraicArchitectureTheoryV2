import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedEndpointRecovery

/-! # Reading every comparison through the actual projections

## Implementation notes

Compare functors into the original fixed endpoint fiber.
This keeps the projection on the entire marked arrow without
requiring dependent casts between its source and target.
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

/-- Corollary 8.9. Reading the original fixed record after
recovery agrees on all comparisons with applying the actual
endpoint comparison from Theorem 8.6 to the syntax record. -/
theorem framedEndpointRecovery_record {Z : Type*} :
    letI := independentLawfulGroupoid J T
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z),
      let L := candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed
      let B := Discrete.functor (fun v : V => Discrete.mk v.val)
      (framedEndpointRecovery J T decl edge side fixed E V).functor ⋙
        CategoricalPullback.π₁ E B = CategoricalPullback.π₁ (L ⋙ E) B ⋙ L := by
  letI := independentLawfulGroupoid J T
  intro E V L B
  exact (evaluatedRecoveryOver ev (edgeMap ⋙ side.functor _) fixed E V).property

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
