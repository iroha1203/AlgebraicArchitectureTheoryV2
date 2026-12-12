import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEvaluatedRecoveryOver
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNormalForm
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # Theorem 8.6 at either fixed endpoint

## Implementation notes

Keep the full independent evaluation as a parameter here.
The comparison used on records is the generated syntax
equivalence on the very same original locus.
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

/-- Corollary 8.9. Recover the entire endpoint fiber with
its given evaluation and the subset witness in (8.1). -/
def framedEndpointRecovery {Z : Type*} :
    letI := independentLawfulGroupoid J T
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z),
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V ≌
      EvaluatedFiber E V := by
  letI := independentLawfulGroupoid J T
  intro E V
  let F := edgeMap ⋙ side.functor _
  exact (evaluatedRecoveryOver ev F fixed E V).val

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
