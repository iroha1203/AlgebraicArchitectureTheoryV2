import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedStrictRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalCandidates

/-! # Conditional solutions of the arithmetic Laws on a finite free diagram

## Implementation notes

The evaluation of Construction 8.8 sees the identification of the
actual endpoint. Form the conditional fiber over the original marked
diagram that satisfies every vertex Law. Fixing only its coordinate matrices would
lose evaluations that distinguish different identifications.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndexedExecution PolynomialTotalTerminals

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {R : Type u} [CommRing R] [Algebra k R]
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)


variable (edge : S.Edge) (side : EndpointChoice)
  (fixed : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

local notation "gate" => indexedModels (R := R) L J
local notation "ev" => indexedEvaluation (R := R) L J
local notation "edgeMap" => (ObjectProperty.ι (gate) ⋙ FinitePolynomialConditional.edgeReadout (R := R) P S same J edge)

/-- Corollary 8.9. The full indexed syntax over all arithmetic Laws
recovers every independent solution, with its prescribed identification. -/
def freeSolutions {Z : Type*} :
    letI := indexedSemanticGroupoid (R := R) P S same J
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) S same (index L J)
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z),
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V ≌
      EvaluatedFiber E V := by
  letI := indexedSemanticGroupoid (R := R) P S same J
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) S same (index L J)
  intro E V
  exact (evaluatedRecoveryOver ev (edgeMap ⋙ side.functor _) fixed E V).val

/-- The same solutions are equivalent to the presentation with
identity identification after expanding the original records. -/
def freeStrict {Z : Type*} :
    letI := indexedSemanticGroupoid (R := R) P S same J
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) S same (index L J)
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z),
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V ≌
      EvaluatedFiber ((strictEndpointPresentation edgeMap side fixed).functor ⋙ E) V := by
  letI := indexedSemanticGroupoid (R := R) P S same J
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) S same (index L J)
  intro E V
  exact (freeSolutions L J edge side fixed E V).trans
    (evaluatedPresentation (strictEndpointPresentation edgeMap side fixed) E V).symm

end SHIGURE.ConstrainedChanges.DiagramLaws
